import Lean.Compiler.IR
import Lydite.Prelude
import Lydite.Helpers
import Lydite.Public
import Lydite.Collect

open Lean IR

namespace Lydite

def version := "0.1.0"

def varName (x : VarId) : String := s!"x_{x.idx}"

def argStr : Arg → String
  | .var x => varName x
  | .erased => "nil"

def argsStr (ys : Array Arg) : String := ", ".intercalate (ys.map argStr).toList

partial def jumpCounts : FnBody → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | .jmp j _, m => m.insert j.idx (m.getD j.idx 0 + 1)
  | .jdecl _ _ v b, m => jumpCounts b (jumpCounts v m)
  | .case _ _ _ alts, m => alts.foldl (fun m alt => jumpCounts alt.body m) m
  | b, m => if b.isTerminal then m else jumpCounts b.body m

partial def joinPoints :
    FnBody → Array (JoinPointId × Array Param × FnBody) → Array (JoinPointId × Array Param × FnBody)
  | .jdecl j xs v b, acc => joinPoints b (joinPoints v (acc.push (j, xs, v)))
  | .case _ _ _ alts, acc => alts.foldl (fun acc alt => joinPoints alt.body acc) acc
  | b, acc => if b.isTerminal then acc else joinPoints b.body acc

partial def hasSelfTailCall (self : Name) : FnBody → Bool
  | .vdecl x _ (.fap c ..) (.ret (.var r)) => c == self && r == x
  | .jdecl _ _ v b => hasSelfTailCall self v || hasSelfTailCall self b
  | .case _ _ _ alts => alts.any (hasSelfTailCall self ·.body)
  | b => !b.isTerminal && hasSelfTailCall self b.body

def exprVars : IR.Expr → Array VarId
  | .fap _ ys .. | .pap _ ys .. | .ctor _ ys => args ys
  | .reuse x _ _ ys | .ap x ys => (args ys).push x
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => #[x]
  | .lit _ => #[]
where args (ys : Array Arg) := ys.filterMap fun | .var x => some x | .erased => none

-- Not the bodies below it.
def reads : FnBody → Array VarId
  | .vdecl _ _ e _ => exprVars e
  | .case _ x _ _ | .setTag x _ _ | .inc x _ _ _ _ | .dec x _ _ _ _ => #[x]
  | .ret a => exprVars.args #[a]
  | .jmp _ ys => exprVars.args ys
  | .set x _ y _ => (exprVars.args #[y]).push x
  | .uset x _ y _ | .sset x _ _ y _ _ => #[x, y]
  | .jdecl .. | .del .. | .unreachable => #[]

partial def boundCount : FnBody → Nat
  | .jdecl _ ps v b => ps.size + boundCount v + boundCount b
  | .case _ _ _ alts => alts.foldl (· + boundCount ·.body) 0
  | b => if b.isTerminal then 0 else (if b matches .vdecl .. then 1 else 0) + boundCount b.body

abbrev Live := Std.TreeSet Nat

structure LiveAfter where
  vars : Std.HashMap Nat Live := {}
  joins : Std.HashMap Nat Live := {}

-- Not scoped: ids are unique in a declaration, so one map holds what is still read after each binding.
partial def live (b : FnBody) : StateM LiveAfter Live := do
  let use (xs : Array VarId) (s : Live) : Live := xs.foldl (·.insert ·.idx) s
  match b with
  | .vdecl x _ _ rest =>
    let after := (← live rest).erase x.idx
    modify fun s => { s with vars := s.vars.insert x.idx after }
    return use (reads b) after
  | .jdecl j ps v b =>
    let after := ps.foldl (·.erase ·.x.idx) (← live v)
    modify fun s => { s with joins := s.joins.insert j.idx after }
    live b
  | .case _ _ _ alts => return use (reads b) (← alts.foldlM (fun s alt => return s.insertMany (← live alt.body)) {})
  | .jmp j _ => return use (reads b) ((← get).joins.getD j.idx {})
  | b => if b.isTerminal then return use (reads b) {} else return use (reads b) (← live b.body)

def freeVars (x : VarId) (b : FnBody) : List VarId :=
  ((live b).run' {}).run.erase x.idx |>.toList.map (⟨·⟩)

-- Not one name per variable: a name is free again once its variable is no longer read.
partial def reuseNames (after : LiveAfter) (taken : Live) (names : Std.HashMap Nat Nat) (b : FnBody) : FnBody :=
  let name (i : Nat) : Nat := names.getD i i
  let var (x : VarId) : VarId := ⟨name x.idx⟩
  let fresh (used : Live) : Nat := Id.run do
    for i in [1:used.size + 1] do unless used.contains i do return i
    return used.size + 1
  let busy (l : Live) : Live := l.foldl (fun s i => s.insert (name i)) taken
  let go := reuseNames after taken names
  match b with
  | .vdecl x t e b =>
    let i := fresh (busy (after.vars.getD x.idx {}))
    .vdecl ⟨i⟩ t (MapVars.mapExpr var e) (reuseNames after taken (names.insert x.idx i) b)
  | .jdecl j ps v b => Id.run do
    let mut used := busy (after.joins.getD j.idx {})
    let mut inner := names
    let mut qs := #[]
    for p in ps do
      let i := fresh used
      used := used.insert i
      inner := inner.insert p.x.idx i
      qs := qs.push { p with x := ⟨i⟩ }
    return .jdecl j qs (reuseNames after taken inner v) (go b)
  | .case t x ty alts => .case t (var x) ty (alts.map (·.modifyBody go))
  | .ret a => .ret (MapVars.mapArg var a)
  | .jmp j ys => .jmp j (MapVars.mapArgs var ys)
  | .set x i y b => .set (var x) i (MapVars.mapArg var y) (go b)
  | .setTag x c b => .setTag (var x) c (go b)
  | .uset x i y b => .uset (var x) i (var y) (go b)
  | .sset x i o y t b => .sset (var x) i o (var y) t (go b)
  | .inc x n c p b => .inc (var x) n c p (go b)
  | .dec x n c p b => .dec (var x) n c p (go b)
  | .del x b => .del (var x) (go b)
  | .unreachable => .unreachable

-- Not more: YJIT in Ruby 4.0.0 to 4.0.5 mixes up the locals of a method with over 256 (Ruby bug 22074). The rest is
-- for `constants`, `state`, `stack` and the like. Not a guarantee: values all in use at once cannot share a name.
def maxVars := 240

partial def callsSelf (self : Name) : FnBody → Bool
  | .vdecl _ _ (.fap c ..) b => c == self || callsSelf self b
  | .jdecl _ _ v b => callsSelf self v || callsSelf self b
  | .case _ _ _ alts => alts.any (callsSelf self ·.body)
  | b => !b.isTerminal && callsSelf self b.body

partial def cutCalls (self : Name) (scope : List (JoinPointId × Array Param × FnBody)) (b : FnBody) :
    StateM (Array (VarId × FnBody)) FnBody := do
  match b with
  | .vdecl x t e@(.fap c ..) b =>
    if c == self then
      if let .ret (.var r) := b then if r == x then return .vdecl x t e b
      let rest := scope.foldl (init := b) fun b (j, ps, v) => if (jumpCounts b {}).contains j.idx then .jdecl j ps v b else b
      let k := (← get).size
      modify (·.push (x, rest))
      -- Not `x`: in a large method another variable may have its name.
      return .vdecl ⟨k⟩ t e .unreachable
    return .vdecl x t e (← cutCalls self scope b)
  | .jdecl j ps v b =>
    let v' ← cutCalls self scope v
    let b ← cutCalls self ((j, ps, v) :: scope) b
    return if (jumpCounts b {}).contains j.idx then .jdecl j ps v' b else b
  | .case t x ty alts => return .case t x ty (← alts.mapM fun
    | .ctor i b => return .ctor i (← cutCalls self scope b)
    | .default b => return .default (← cutCalls self scope b))
  | b => if b.isTerminal then return b else return b.setBody (← cutCalls self scope b.body)

abbrev Path := List (Option Nat × Nat)

partial def descents (self : Name) (b : FnBody) (ctors : Std.HashMap Nat Nat := {})
    (paths : Std.HashMap Nat (Nat × Path) := {}) : Array (Array (Option (Nat × Path))) :=
  match b with
  | .vdecl x _ (.proj i p) b =>
    let (root, path) := paths.getD p.idx (p.idx, [])
    descents self b ctors (paths.insert x.idx (root, path ++ [(ctors.get? p.idx, i)]))
  | .vdecl _ _ (.fap c ys ..) b =>
    let rest := descents self b ctors paths
    if c == self then rest.push (ys.map fun | .var y => paths.get? y.idx | .erased => none) else rest
  | .jdecl _ _ v b => descents self v ctors paths ++ descents self b ctors paths
  | .case _ x _ alts => alts.flatMap fun
    | .ctor i b => descents self b (ctors.insert x.idx i.cidx) paths
    | .default b => descents self b ctors paths
  | b => if b.isTerminal then #[] else descents self b.body ctors paths

-- Not for one path inside the other: `xs` and its tail are on one line.
def forks : Path → Path → Bool
  | (k, i) :: p, (l, j) :: q => if k == l && i == j then forks p q else k == l
  | _, _ => false

-- Not any two fields: only what came from the parameter it is passed as makes the recursion go down.
def followsTree (self : Name) (xs : Array Param) (b : FnBody) : Bool :=
  let calls := descents self b |>.map fun c => (xs.zip c).map fun (x, d) => d.bind fun (root, p) => if root == x.x.idx then some p else none
  calls.any fun c => calls.any fun d => (c.zip d).any fun
    | (some p, some q) => forks p q
    | _ => false

structure Ctx where
  decls : Std.HashMap Name Decl
  self : Name
  params : Array Param
  loop : Bool
  countsDepth : Bool := false
  inlined : Std.HashMap Nat (Array Param × FnBody)
  states : Std.HashMap Nat (Nat × Array Param)
  saves : Array (List String) := #[]
  ret : String → List String

structure Constant where
  code : String
  name : String
  value : String

def Constant.set (c : Constant) : String := s!"    {c.name} = {c.value}\n"

-- Not each constant where it is used: once compiled code calls a method for the first time, YJIT gives up at the
-- constants in it that Ruby has not read yet, and with several the method stays slow for good.
def constants : List Constant :=
  [⟨"Lydite.", "lib", "Lydite"⟩, ⟨"::Integer ", "int", "::Integer"⟩, ⟨"::Encoding::UTF_8", "utf8", "::Encoding::UTF_8"⟩,
   helperClass "Closure" "closure", helperClass "Thunk" "thunk", helperClass "CtorN" "cN"] ++
    (List.range (ctorWidth + 1)).map fun k => helperClass s!"Ctor{k}" s!"c{k}"
where helperClass (cls name : String) : Constant := ⟨s!"Lydite::{cls}.", name, s!"Lydite::{cls}"⟩

structure EmitState where
  helpers : List Helper := []
  used : List String := []

abbrev FnM := StateT EmitState (Except String)

abbrev EmitM := ReaderT Ctx FnM

def need (h : Helper) : FnM Unit :=
  modify fun s => if s.helpers.contains h then s else { s with helpers := h :: s.helpers }

-- Not on finished code: a String literal of the Lean program may hold the same text.
def hoist (template : String) : FnM String :=
  constants.foldlM (init := template) fun s c => do
    let t := s.replace c.code (c.name ++ (c.code.drop c.value.length).toString)
    if t != s then modify fun st => { st with used := c.name :: st.used }
    return t

def constant (name : String) : FnM String := do
  modify fun st => { st with used := name :: st.used }
  return name

def withConstants (emit : FnM String) : FnM String := do
  modify ({ · with used := [] })
  let code ← emit
  let used := (← get).used
  return String.join ((constants.filter (used.contains ·.name)).map Constant.set) ++ code

-- Not a name one can write: a declaration of the program must not be taken for it.
def bucketOf : Name := .mkNum `Lydite.bucketOf 0

def callStr (c : Name) (ys : Array Arg) : EmitM String := do
  if c == bucketOf then
    need .bucket
    return ← hoist s!"Lydite.bucket({argsStr ys})"
  match (← read).decls.get? c with
  | some (.extern f ps _ ext) =>
    -- Not passing erased args: externs take only relevant params, as in EmitC.
    let ys := (ps.zip ys).filter (fun (p, _) => !p.ty.isErased) |>.map (·.2)
    let n := externName f ext
    let some e := Prelude.find? n | throw s!"`{c}` was not collected"
    for h in e.helpers do need h
    return expandExternPattern (← hoist e.ruby) (ys.map argStr).toList
  | some (.fdecl ..) =>
    let ctx ← read
    return s!"{methodName c}({argsStr ys}{if ctx.countsDepth && c == ctx.self then ", depth + 1" else ""})"
  | none => throw s!"`{c}` was not collected"

def ctorStr (i : CtorInfo) (ys : Array Arg) : EmitM String := do
  need .ctor
  hoist (newCtor (toString i.cidx) (ys.map argStr).toList)

-- Not a plain match: Lean 4.37 has no `LitVal.byteArray`.
def bytesLit? : LitVal → Option ByteArray := by
  first
  | exact fun | .byteArray v => some v | _ => none
  | exact fun _ => none

def litStr (l : LitVal) : EmitM String := do
  if let some v := bytesLit? l then return s!"[{", ".intercalate (v.toList.map toString)}].pack(\"C*\")"
  else if let .num n := l then return toString n
  else if let .str v := l then return rubyStr v
  else throw "unsupported literal"

def exprStr : IR.Expr → EmitM String
  | .fap c ys .. => callStr c ys
  | .box _ x | .unbox x => return varName x
  | .lit l => litStr l
  | .ctor i ys =>
    if i.isScalar && ys.isEmpty then return toString i.cidx
    else ctorStr i ys
  -- Not reusing cells: a Ruby allocation is as cheap as rewriting one.
  | .reset _ _ => return "nil"
  | .reuse _ i _ ys => ctorStr i ys
  | .proj i x => return fieldOf (varName x) i
  | .uproj i x => return s!"{varName x}.scalars[{scalarKey i 0}]"
  | .sproj n o x => return s!"{varName x}.scalars[{scalarKey n o}]"
  | .pap c ys .. => do
    let some d := (← read).decls.get? c | throw s!"`{c}` was not collected"
    -- Not handling extern targets: IR always partially applies an extern's `_boxed` wrapper.
    if d matches .extern .. then throw s!"partial application of extern `{c}`"
    need .closure
    hoist s!"Lydite::Closure.new(method(:{methodName c}), {d.params.size}, [{argsStr ys}])"
  | .ap x ys => do
    need .apply
    let n := if ys.size ≤ 2 then toString ys.size else ""
    hoist s!"Lydite.apply{n}({varName x}, {argsStr ys})"
  -- Not `Lydite.shared?`: only a constructor is reset, and this check runs on every loop turn.
  | .isShared x => return s!"({varName x}.rc != 1 ? 1 : 0)"

def pad (ind : Nat) : String := "".pushn ' ' ind

def assignParams (ind : Nat) (xs : Array Param) (ys : Array Arg) : String :=
  if xs.isEmpty then ""
  else s!"{pad ind}{", ".intercalate (xs.map (varName ·.x)).toList} = {argsStr ys}\n"

def restart (ctx : Ctx) (ind : Nat) (ys : Array Arg) : String :=
  let state := if ctx.states.isEmpty then "" else s!"{pad ind}state = 0\n"
  assignParams ind ctx.params ys ++ state ++ s!"{pad ind}next\n"

def retStr (ind : Nat) (v : String) : EmitM String := do
  return String.join (((← read).ret v).map (s!"{pad ind}{·}\n"))

-- Not a call for a small number: IR marks a value that may be one, and loops count with them.
def skipScalar (mayBeScalar : Bool) (x : VarId) : String :=
  if mayBeScalar then s!" unless ::Integer === {varName x}" else ""

-- Not any later `dec`: between the projection and the `dec` nothing else may see the constructor.
partial def dropsNext (p : VarId) : FnBody → Bool
  | .dec q _ _ _ b => q == p || dropsNext p b
  | .inc q _ _ _ b => q != p && dropsNext p b
  | .vdecl x _ (.proj ..) b => x != p && dropsNext p b
  | _ => false

-- Not with anything in between: until the `dec` the fields have one holder more than their counts say.
partial def unpacks (p : VarId) (b : FnBody) (fields : Array (VarId × Nat) := #[]) (counted : List Nat := []) :
    Option (Array (VarId × Nat) × FnBody) :=
  match b with
  | .vdecl x _ (.proj i q) b =>
    if p == q && x != p && !fields.any (fun (y, j) => y == x || j == i) then unpacks p b (fields.push (x, i)) counted else none
  | .inc x 1 _ _ b =>
    if fields.any (·.1 == x) && !counted.contains x.idx then unpacks p b fields (x.idx :: counted) else none
  | .dec q 1 _ _ b =>
    if p == q && 2 ≤ fields.size && fields.size ≤ ctorWidth && counted.length == fields.size &&
      fields.all (·.2 < fields.size) then some (fields, b) else none
  | _ => none

partial def emitBody (ind : Nat) : FnBody → EmitM String
  | .vdecl x _ (.fap c ys ..) (.ret (.var r)) => do
    let ctx ← read
    if ctx.loop && c == ctx.self && r == x then return restart ctx ind ys
    if r == x then return ← retStr ind (← callStr c ys)
    return s!"{pad ind}{varName x} = {← callStr c ys}\n" ++ (← retStr ind (varName r))
  | .vdecl x _ (.proj i p) (.inc y 1 c q b) => do
    if let some (fields, rest) := unpacks p (.vdecl x .tobject (.proj i p) (.inc y 1 c q b)) then
      for h in [Helper.ctor, .rc] do need h
      let src := varName p
      let reads := fields.toList.map fun (x, i) => s!"{pad ind}{varName x} = {fieldOf src i}\n"
      let takes ← fields.toList.mapM fun (x, _) => hoist s!"{pad ind}  Lydite.take({varName x}, {src})\n"
      -- Not always counting: when all its fields move out of a constructor nothing else holds, no count changes.
      return String.join reads ++ s!"{pad ind}unless {src}.rc == 1 && {← constant s!"c{fields.size}"} === {src}\n" ++
        String.join takes ++ (← hoist s!"{pad ind}  Lydite.dec({src})\n") ++ s!"{pad ind}end\n" ++ (← emitBody ind rest)
    if x == y && x != p && dropsNext p b then
      need .rc
      return s!"{pad ind}{varName x} = {← hoist s!"Lydite.take({fieldOf (varName p) i}, {varName p})"}\n" ++ (← emitBody ind b)
    return s!"{pad ind}{varName x} = {← exprStr (.proj i p)}\n" ++ (← emitBody ind (.inc y 1 c q b))
  | .vdecl x _ e b => do
    let ctx ← read
    if let .fap c ys .. := e then if c == ctx.self then if let some saved := ctx.saves[x.idx]? then
      return s!"{pad ind}stack << {" << ".intercalate saved}\n" ++ restart ctx ind ys
    return s!"{pad ind}{varName x} = {← exprStr e}\n" ++ (← emitBody ind b)
  | .jdecl _ _ _ b => emitBody ind b
  | .inc x n c _ b => do
    need .rc
    let call := if n == 1 then s!"inc({varName x})" else s!"inc_by({varName x}, {n})"
    return (← hoist s!"{pad ind}Lydite.{call}{skipScalar c x}\n") ++ (← emitBody ind b)
  | .dec x n c _ b => do
    need .rc
    return String.join (List.replicate n (← hoist s!"{pad ind}Lydite.dec({varName x}){skipScalar c x}\n")) ++ (← emitBody ind b)
  | .del _ b => emitBody ind b
  | .case _ x ty alts => do
    let scrut ← if ty.isScalar then pure (varName x) else do need .tag; hoist s!"Lydite.tag({varName x})"
    let mut out := s!"{pad ind}case {scrut}\n"
    for alt in alts do
      match alt with
      | .ctor i b => out := out ++ s!"{pad ind}when {i.cidx}\n" ++ (← emitBody (ind + 2) b)
      | .default b => out := out ++ s!"{pad ind}else\n" ++ (← emitBody (ind + 2) b)
    return out ++ s!"{pad ind}end\n"
  | .ret a => retStr ind (argStr a)
  | .jmp j ys => do
    let ctx ← read
    if let some (k, xs) := ctx.states.get? j.idx then
      return assignParams ind xs ys ++ s!"{pad ind}state = {k}\n{pad ind}next\n"
    let some (xs, v) := ctx.inlined.get? j.idx | throw s!"unknown join point block_{j.idx}"
    return assignParams ind xs ys ++ (← emitBody ind v)
  | .set x i y b => return s!"{pad ind}{fieldOf (varName x) i} = {argStr y}\n" ++ (← emitBody ind b)
  | .setTag x c b => return s!"{pad ind}{varName x}.tag = {c}\n" ++ (← emitBody ind b)
  | .uset x i y b => return s!"{pad ind}{varName x}.scalars![{scalarKey i 0}] = {varName y}\n" ++ (← emitBody ind b)
  | .sset x i o y _ b => return s!"{pad ind}{varName x}.scalars![{scalarKey i o}] = {varName y}\n" ++ (← emitBody ind b)
  | .unreachable => do
    return s!"{pad ind}raise {rubyStr s!"lydite: unreachable code in {(← read).self}"}\n"

def paramList (xs : Array Param) : String := ", ".intercalate (xs.map (varName ·.x)).toList

-- Not a type check per value: these externs always give a Ruby Integer.
def numberExtern (n : String) : Bool :=
  -- Not by name alone: these give an `Option Nat` and a String.
  !["lean_string_slice_to_nat", "lean_nat_big_to_decimal"].contains n && (
  n.startsWith "lean_nat_" || n.startsWith "lean_int_" || n.endsWith "_to_nat" || n.endsWith "_to_int" ||
    [`lean_string_length, `lean_string_utf8_byte_size, `lean_array_get_size, `lean_array_size].contains (.mkSimple n))

-- Not by the result: `lean_array_size` gives a number but takes an Array.
def numberArgs (n : String) : Bool := n.startsWith "lean_nat_" || n.startsWith "lean_int_"

-- Not kept: a number never has a holder count in Ruby, and a module constant is shared for good (`persist`).
-- Not one set for the whole body: with dependent types a variable can be a number in one branch and an Array in another.
partial def dropCounts (decls : Std.HashMap Name Decl) (b : FnBody) (numbers : Std.HashSet Nat := {}) : FnBody :=
  match b with
  | .vdecl x t e b =>
    let numbers := match e with
      | .lit (.num _) => numbers.insert x.idx
      | .fap c ys .. => match decls.get? c with
        | some (.extern f ps _ ext) => Id.run do
          let n := externName f ext
          let mut s := if numberExtern n then numbers.insert x.idx else numbers
          if numberArgs n then
            for p in ps, y in ys do
              if let .var y := y then unless p.ty.isErased do s := s.insert y.idx
          return s
        | some (.fdecl (xs := #[]) ..) => numbers.insert x.idx
        | _ => numbers
      | _ => numbers
    .vdecl x t e (dropCounts decls b numbers)
  | .inc x n c p b =>
    let b := dropCounts decls b numbers
    if numbers.contains x.idx then b else .inc x n c p b
  | .dec x n c p b =>
    let b := dropCounts decls b numbers
    if numbers.contains x.idx then b else .dec x n c p b
  | .jdecl j ps v b => .jdecl j ps (dropCounts decls v numbers) (dropCounts decls b numbers)
  | .case t x ty alts => .case t x ty (alts.map (·.modifyBody (dropCounts decls · numbers)))
  | b => if b.isTerminal then b else b.setBody (dropCounts decls b.body numbers)

structure Buckets where
  steps : Std.HashSet Nat := {}
  -- Not `live` at each step: it reads the rest of the body. One set will do, as no two variables share a name yet.
  used : Std.HashSet Nat := {}

-- Not the steps of `Std.DHashMap.Internal.mkIdx` one by one: a hash is mostly above 62 bits, and Ruby allocates an
-- Integer for each step on one.
partial def foldBuckets (b : FnBody) (defs : Std.HashMap Nat IR.Expr := {}) : StateM Buckets FnBody := do
  let read (b : FnBody) := modify fun s => { s with used := (reads b).foldl (·.insert ·.idx) s.used }
  match b with
  | .vdecl x t e b =>
    let found := bucket? e
    if let some (_, steps) := found then modify fun s => { s with steps := s.steps.insertMany steps }
    let e := (found.map (·.1)).getD e
    let b ← foldBuckets b (defs.insert x.idx e)
    let s ← get
    if s.steps.contains x.idx && !s.used.contains x.idx then return b
    read (.vdecl x t e b)
    return .vdecl x t e b
  | .jdecl j ps v b => return .jdecl j ps (← foldBuckets v defs) (← foldBuckets b defs)
  | .case t x ty alts =>
    read b
    return .case t x ty (← alts.mapM fun
      | .ctor i b => return .ctor i (← foldBuckets b defs)
      | .default b => return .default (← foldBuckets b defs))
  | b =>
    read b
    if b.isTerminal then return b else return b.setBody (← foldBuckets b.body defs)
where
  call? (c : Name) (x : VarId) : Option (VarId × Option VarId) :=
    match defs.get? x.idx with
    | some (.fap d #[.var y] ..) => if d == c then some (y, none) else none
    | some (.fap d #[.var y, .var z] ..) => if d == c then some (y, some z) else none
    | _ => none
  fold? (n : Nat) (x : VarId) : Option (VarId × List Nat) := do
    let (h, some s) ← call? ``UInt64.xor x | none
    let (h', some k) ← call? ``UInt64.shiftRight s | none
    let some (.lit (.num m)) := defs.get? k.idx | none
    if h == h' && m == n then some (h, [x.idx, s.idx, k.idx]) else none
  bucket? : IR.Expr → Option (IR.Expr × List Nat)
    | .fap ``USize.land #[.var x, mask] .. => do
      let (y, none) ← call? ``UInt64.toUSize x | none
      let (z, low) ← fold? 16 y
      let (h, high) ← fold? 32 z
      return (mkFap bucketOf #[.var h, mask], x.idx :: low ++ high)
    | _ => none

def layout (f : Name) (bodies : Array FnBody) : FnM (Array (JoinPointId × Array Param × FnBody) × Bool) := do
  let counts := bodies.foldl (fun m b => jumpCounts b m) {}
  let mut jps := #[]
  for b in bodies do
    let mut seen : Std.HashSet Nat := {}
    for jp in joinPoints b #[] do
      if seen.contains jp.1.idx then throw s!"`{f}` reuses join point block_{jp.1.idx}"
      seen := seen.insert jp.1.idx
      -- Not twice: two self calls can continue at the same join point.
      if counts.contains jp.1.idx && !jps.any (·.1.idx == jp.1.idx) then jps := jps.push jp
  return (jps, jps.any fun jp => counts.getD jp.1.idx 0 ≥ 2 && !jp.2.2 matches .ret _)

def emitLoop (ctx : Ctx) (ind : Nat) (cond : String) (jps : Array (JoinPointId × Array Param × FnBody)) (shared : Bool)
    (entry : Nat → EmitM String) : FnM String := do
  -- Not a state for a join point that only returns: every jump can do that itself.
  let (inlined, jps) := jps.partition fun (_, _, v) => !shared || v matches .ret _
  let ctx := { ctx with inlined := .ofList (inlined.map fun (j, ps, v) => (j.idx, ps, v)).toList }
  if !shared then
    if cond.isEmpty then return ← (entry ind).run ctx
    return s!"{pad ind}while {cond}\n" ++ (← (entry (ind + 2)).run ctx) ++ s!"{pad ind}end\n"
  -- Not inlining single-use join points beside shared ones: the inlined body could land after
  -- a `when` block that reads its variables, and Ruby resolves locals in text order.
  let ctx := { ctx with states := .ofList (jps.mapIdx fun k (j, ps, _) => (j.idx, k + 1, ps)).toList }
  -- Not assigning params only at jumps: a jump can follow the block that reads them, and Ruby
  -- resolves locals in text order.
  let params := jps.flatMap (·.2.1) |>.map (varName ·.x)
  let declare := if params.isEmpty then "" else s!"{pad ind}{" = ".intercalate params.toList} = nil\n"
  let stop := if cond.isEmpty || cond == "true" then "" else s!"{pad (ind + 4)}break unless {cond}\n\n"
  let mut out := s!"{pad ind}state = 0\n" ++ declare ++ s!"{pad ind}while true\n{pad ind}  case state\n{pad ind}  when 0\n" ++ stop ++
    (← (entry (ind + 4)).run ctx)
  for (_, _, v) in jps, k in [1:jps.size + 1] do
    out := out ++ s!"{pad ind}  when {k}\n" ++ (← (emitBody (ind + 4) v).run ctx)
  return out ++ s!"{pad ind}  end\n{pad ind}end\n"

-- Not plain recursion for one self call per call: a list of 1,000 would overflow a Fiber. One loop goes down
-- saving what the rest of each call needs, and another runs those rests from the last call back.
def emitLinear (ctx : Ctx) (body : FnBody) (calls : Array (VarId × FnBody)) : FnM String := do
  let frames := calls.map fun (x, rest) => (freeVars x rest).map varName
  let saved := frames.mapIdx fun k vars =>
    if calls.size > 1 then vars ++ [toString k] else if vars.isEmpty then ["nil"] else vars
  let (jps, shared) ← layout ctx.self #[body]
  let down ← emitLoop { ctx with loop := true, saves := saved, ret := fun v => [s!"r = {v}", "break"] } 4 "true" jps shared (emitBody · body)
  let (jps, shared) ← layout ctx.self (calls.map (·.2))
  let ret := fun v => if shared then [s!"r = {v}", "state = 0", "next"] else [s!"r = {v}"]
  let resume (ind : Nat) (k : Nat) : EmitM String := do
    let vars := frames[k]!
    let pops := vars.reverse.map fun v => s!"{pad ind}{v} = stack[i -= 1]\n"
    let pops := if calls.size == 1 && vars.isEmpty then [s!"{pad ind}i -= 1\n"] else pops
    let (x, rest) := calls[k]!
    return String.join pops ++ s!"{pad ind}{varName x} = r\n" ++ (← emitBody ind rest)
  let up ← emitLoop { ctx with ret } 4 "i > 0" jps shared fun ind => do
    if calls.size == 1 then return ← resume ind 0
    let mut out := s!"{pad ind}case stack[i -= 1]\n"
    for k in [0:calls.size] do out := out ++ s!"{pad ind}when {k}\n" ++ (← resume (ind + 2) k)
    return out ++ s!"{pad ind}end\n"
  return "    stack = []\n" ++ down ++ "    i = stack.size\n" ++ up ++ "    r\n"

-- Not near the 750 levels a Fiber holds: such functions call each other, and each adds up to this many.
def maxPlainDepth := 64

-- Not more: each variable takes stack in every level, and a Fiber's stack has 16,384 slots.
def maxPlainVars := 48

def callsBack (decls : Std.HashMap Name Decl) (f : Name) (body : FnBody) : Bool := Id.run do
  let mut todo := (calls body #[]).filter (· != f)
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if c == f then return true
    unless seen.contains c do
      seen := seen.insert c
      if let some (.fdecl (body := b) ..) := decls.get? c then todo := calls b todo
  return false

def emitFn (decls : Std.HashMap Name Decl) (name : String) (f : Name) (xs : Array Param) (body : FnBody) :
    FnM String := do
  let header (name : String) := if xs.isEmpty then s!"  def {name}\n" else s!"  def {name}({paramList xs})\n"
  let ctx : Ctx := { decls, self := f, params := xs, loop := false, inlined := {}, states := {}, ret := ([·]) }
  let lean := body
  let body := dropCounts decls ((foldBuckets lean).run' {}).run
  let count := boundCount body
  let body := if xs.size + count ≤ maxVars then body else
    reuseNames ((live body).run {}).run.2 (xs.foldl (·.insert ·.x.idx) {}) {} body
  let (cut, calls) := (cutCalls f [] body).run #[]
  -- Not for a tree, whether one call visits all of it or picks a side: it is seldom deep, and plain calls are faster.
  if !calls.isEmpty && !calls.any (callsSelf f ·.2) && !followsTree f xs lean then
    let linear := (← withConstants (emitLinear ctx cut calls)) ++ "  end\n"
    -- Not for the Lean body behind a native method: its self calls go through that method.
    if xs.isEmpty || name != methodName f then return header name ++ linear
    -- Not when other functions call it back: each level of a rose tree would add up to 64 frames, not one.
    if count > maxPlainVars || callsBack decls f lean then return header name ++ linear
    -- Not the loops alone: with YJIT a plain call is up to 2.5x faster on a short list.
    let plain ← withConstants (emitPlain { ctx with countsDepth := true } body)
    -- Not lower case: a public method may be named `l_f_loop!`.
    let deep := s!"{name}_Loop!"
    -- Not a direct call: YJIT would compile the loops before their constants are cached, and they would stay 3x slower.
    let switch := s!"    return public_send(:{deep}, {paramList xs}) if depth == {maxPlainDepth}\n\n"
    return s!"  def {name}({paramList xs}, depth = 0)\n{switch}{plain}  end\n\n{header deep}{linear}"
  return header name ++ (← withConstants (emitPlain ctx body)) ++ "  end\n"
where emitPlain (ctx : Ctx) (body : FnBody) : FnM String := do
  let (jps, shared) ← layout f #[body]
  let loop := shared || (!xs.isEmpty && hasSelfTailCall f body)
  let ctx := if loop then { ctx with loop, ret := fun v => [s!"return {v}"] } else ctx
  emitLoop ctx 4 (if loop then "true" else "") jps shared (emitBody · body)

-- Not left to the caller: the Lean code it replaces consumes its owned arguments.
def native (m : String) (xs : Array Param) (ruby : String) (args : List String) (consumes : Bool) (guard := "") :
    FnM String := do
  let owned := xs.filter fun p => !consumes && p.ty.isObj && !p.borrow
  unless owned.isEmpty do need .rc
  let body ← withConstants do
    let guard ← hoist guard
    let call := expandExternPattern (← hoist ruby) args
    if owned.isEmpty then return s!"{guard}    {call}\n"
    let decs ← owned.toList.mapM fun p => hoist s!"    Lydite.dec({varName p.x}){skipScalar true p.x}\n"
    return s!"{guard}    r = {call}\n{String.join decs}    r\n"
  return s!"  def {m}({paramList xs})\n" ++ body ++ "  end\n"

def emitDecl (decls : Std.HashMap Name Decl) (inits : Name → Option Name) (specs : NameMap SpecCall) : Decl → FnM String
  | .extern .. => return ""
  | .fdecl f xs _ body _ => do
    let m := methodName f
    -- Not at load: a failing initializer would break `require`; it runs on first use instead.
    if let some i := inits f then
      for h in [Helper.once, .persist] do need h
      -- Not `||=`: two threads could both run the initializer, and a `false` value would rerun it.
      return s!"  def {m}\n    return @{m} if defined?(@{m})\n\n    lib = Lydite\n    lib.once do\n      next @{m} if defined?(@{m})\n\n      r = {methodName i}(nil)\n      raise ::IOError, {methodName ``IO.Error.toString}(r.f0) if r.tag == 1\n\n      @{m} = lib.persist(r.f0)\n    end\n  end\n"
    if let some c := specs.find? f then
      return ← replaced m f xs body c.ruby c.args c.helpers c.consumes c.guard
    if let some i := Prelude.findIntrinsic? f then
      return ← replaced m f xs body i.ruby (xs.map (varName ·.x)).toList i.helpers i.consumes i.guard
    if !xs.isEmpty then return ← emitFn decls m f xs body
    -- Not caching inside the init method: a `return` there would skip the store.
    need .persist
    return s!"  def {m}\n    @{m} ||= Lydite.persist(init_{m})\n  end\n\n" ++ (← emitFn decls s!"init_{m}" f xs body)
where replaced (m : String) (f : Name) (xs : Array Param) (body : FnBody) (ruby : String) (args : List String)
    (helpers : List Helper) (consumes : Bool) (guard : Option String) : FnM String := do
  for h in helpers do need h
  let some g := guard | return ← native m xs ruby args consumes
  -- Not a plain suffix: mangling turns a declaration `x_lean` into `x__lean`, but never ends in `!`.
  let lean := s!"{m}_lean!"
  let fallback := s!"    return {lean}({", ".intercalate args}) unless {expandExternPattern g args}\n\n"
  return (← native m xs ruby args consumes fallback) ++ "\n" ++ (← emitFn decls lean f xs body)

def checkExterns (decls : Array Decl) : Except String Unit := do
  let missing := decls.filterMap fun
    | .extern f _ _ ext =>
      let n := externName f ext
      if (Prelude.find? n).isSome then none else some s!"{n} (for `{f}`)"
    | _ => none
  unless missing.isEmpty do
    throw s!"unsupported externs: {", ".intercalate missing.toList}"

def rubyModuleName (mod : Name) : Except String String := do
  let parts := mod.components.map (·.toString)
  for p in parts do
    unless p.front.isUpper do
      throw s!"module `{mod}`: `{p}` must start with an uppercase letter to name a Ruby module"
  return "::".intercalate parts

-- Not every `_` part: a declaration a user wrote may be named `_x` or `spec_1`.
def generatedPart (p : String) : Bool :=
  ["_redArg", "_boxed", "_unsafe_rec", "_override"].contains p ||
    ["_lam_", "_elam_", "_closed_", "_boxed_const_"].any fun pre => p.startsWith pre && (p.drop pre.length).toString.isNat

def specPart (p : String) : Bool := p.startsWith "spec_" && (p.drop 5).toString.isNat

-- Not every subset: a branch with fewer candidates left than cuts to make yields nothing.
def choose (xs : List Nat) (k : Nat) : List (List Nat) :=
  if xs.length < k then [] else if xs.length == k then [xs] else
  match xs, k with
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (choose xs k).map (x :: ·) ++ choose xs (k + 1)

-- Not `Name.toString`: compiler-made parts (`_private`, `_redArg`, `_at_`) hide the declaration a reader wrote.
-- Not by the parts alone: `source` keeps a declaration a user named `_boxed`, `spec_1` or `_at_`.
def leanName (source : Name → Bool) (n : Name) : String := Id.run do
  let join (cs : List Name) := cs.foldl (· ++ ·) .anonymous
  let mut tags : Array String := #[]
  -- Not past a declaration of the source: what remains is a name the user wrote.
  let peel (cs : List Name) (tags : Array String) : List Name × Array String := Id.run do
    let mut cs := cs.reverse
    let mut tags := tags
    for _ in [0:cs.length] do
      let some c := cs.head? | break
      let p := c.toString (escape := false)
      unless !source (join cs.reverse) && generatedPart p do break
      if p.startsWith "_lam_" || p.startsWith "_elam_" then tags := tags.push "lambda"
      if p.startsWith "_closed_" || p.startsWith "_boxed_const_" then tags := tags.push "constant"
      cs := cs.tail
    return (cs.reverse, tags)
  let (cs, ts) := peel n.eraseMacroScopes.components tags
  tags := ts
  if source (join cs) then return (privateToUserName (join cs)).toString ++ (if tags.isEmpty then "" else s!" ({", ".intercalate tags.toList.eraseDups})")
  let ats := cs.filter (· == `_at_) |>.length
  -- Not more than the `_at_`s: each adds one `spec_N`.
  let maxSpecs := (cs.reverse.takeWhile fun c => specPart (c.toString (escape := false))).length |>.min ats
  let split (comps : List Name) (cuts : List Nat) : List (List Name) := Id.run do
    let mut segs : Array (List Name) := #[[]]
    for h : i in [0:comps.length] do
      segs := if cuts.contains i then segs.push [] else segs.modify (segs.size - 1) (· ++ [comps[i]])
    return segs.toList
  let score (segs : List (List Name)) := segs.countP fun seg => source (join (peel seg #[]).1)
  -- Not the first reading: a user may name a caller `spec_1` or a namespace `_at_`, so the reading that names
  -- most declarations wins, and on a tie the one with more specializations, as the compiler names them.
  let mut best : List (List Name) := [cs]
  let mut bestScore := score [cs]
  let mut bestSpecs := 0
  -- Not every reading of a long chain: the subsets grow as 2^n, and only hand-written names are ambiguous.
  let search := ats ≤ 6
  for specs in [(if search then 1 else maxSpecs):maxSpecs + 1] do
    let comps := cs.take (cs.length - specs)
    let positions := (List.range comps.length).filter (comps[·]! == `_at_)
    for cuts in (if search then choose positions specs else [positions.take specs]) do
      let segs := split comps cuts
      let sc := score segs
      if sc > bestScore || (sc == bestScore && specs > bestSpecs) then
        best := segs
        bestScore := sc
        bestSpecs := specs
  let mut names : Array String := #[]
  for seg in best do
    let (seg, ts) := peel seg tags
    tags := ts
    names := names.push (privateToUserName (join seg)).toString
  let kinds := tags.toList.eraseDups
  let base := names[0]! ++ (if kinds.isEmpty then "" else s!" ({", ".intercalate kinds})")
  return names.toList.tail.foldl (fun out t => s!"{out}, specialized for {t}") base

def emitModule (mod : Name) (roots : Array Name) (decls : Array Decl) (api : Api)
    (inits : Name → Option Name := fun _ => none) (specs : NameMap SpecCall := {})
    (source : Name → Bool := fun _ => false) : Except String String := do
  checkExterns decls
  let table := decls.foldl (fun m d => m.insert d.name d) ({} : Std.HashMap Name Decl)
  let irHash := hash (decls.map (toString <| format ·)).toList
  let entries := roots.toList.map fun r => s!"    {rubyStr (toString r)} => :{methodName r},\n"
  let mut out := s!"# Generated by Lydite {version} from {mod} (ir: {String.ofList (Nat.toDigits 16 irHash.toNat)}). Do not edit.\n"
  out := out ++ "# Requires Ruby 4.0+.\n# frozen_string_literal: true\n\n"
  -- Not `module A::B` alone: Ruby raises NameError unless `A` is already defined.
  let path ← rubyModuleName mod
  let parts := path.splitOn "::"
  for k in [1:parts.length] do
    out := out ++ s!"module {"::".intercalate (parts.take k)}; end\n"
  out := out ++ s!"module {path}\n  extend self\n\n"
  out := out ++ "  ENTRYPOINTS = {\n" ++ String.join entries ++ "  }.freeze\n"
  unless api.fns.isEmpty do
    let names := decls.toList.map fun d => s!"    {rubyStr (methodName d.name)} => {rubyStr (leanName source d.name)},\n"
    out := out ++ "  LEAN_NAMES = {\n" ++ String.join names ++ "  }.freeze\n"
  out := out ++ api.ruby
  let mut fns := ""
  let mut helpers := api.helpers
  for d in decls do
    let (s, st) ← (emitDecl table inits specs d).run { helpers }
    helpers := st.helpers
    if !s.isEmpty then fns := fns ++ "\n" ++ s
  let lib := Helper.emit helpers
  if !lib.isEmpty then out := out ++ "\n" ++ lib
  return out ++ fns ++ "end\n"

end Lydite
