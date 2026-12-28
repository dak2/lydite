import Lean.Compiler.IR
import Lydite.Prelude
import Lydite.Spec

open Lean IR

namespace Lydite

def externName (f : Name) (ext : ExternAttrData) : String :=
  match getExternEntryFor ext `c with
  | some (.standard _ n) => n
  | _ => "lydite_" ++ f.mangle ""

-- Not a type check per value: these externs always give a Ruby Integer.
def numberExtern (n : String) : Bool :=
  -- Not by name alone: these give an `Option Nat` and a String.
  !["lean_string_slice_to_nat", "lean_nat_big_to_decimal"].contains n && (
  n.startsWith "lean_nat_" || n.startsWith "lean_int_" || n.endsWith "_to_nat" || n.endsWith "_to_int" ||
    [`lean_string_length, `lean_string_utf8_byte_size, `lean_array_get_size, `lean_array_size].contains (.mkSimple n))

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

partial def lastVar (m : Nat) : FnBody → Nat
  | .vdecl x _ _ b => lastVar (max m x.idx) b
  | .jdecl _ ps v b => lastVar (lastVar (ps.foldl (max · ·.x.idx) m) v) b
  | .case _ _ _ alts => alts.foldl (lastVar · ·.body) m
  | b => if b.isTerminal then m else lastVar m b.body

namespace Walk

-- Not the number the declaration itself records: Lean's later passes do not keep it up to date.
def freshVar (ps : Array Param) (b : FnBody) : Nat := lastVar (ps.foldl (max · ·.x.idx) 0) b + 1

-- Not names one can write: a declaration of the program must not be taken for one of them.
def chars : Name := .mkNum `Lydite.walk 0
def more : Name := .mkNum `Lydite.walk 1
def head : Name := .mkNum `Lydite.walk 2
def tail : Name := .mkNum `Lydite.walk 3
def empty : Name := .mkNum `Lydite.walk 4
def push : Name := .mkNum `Lydite.walk 5
def text : Name := .mkNum `Lydite.walk 6
def size : Name := .mkNum `Lydite.walk 7
def list : Name := .mkNum `Lydite.walk 8

def ruby? (c : Name) : Option String :=
  [(chars, "#1.codepoints"), (more, "#2 < #1.size ? 1 : 0"), (head, "#1[#2]"), (tail, "#1 + 1"), (empty, "[]"),
   (push, "#1 << #2"), (text, "#1.pack(\"U*\")"), (size, "#1.size"), (list, "Lydite.list_of(#1)")].lookup c

def reader? (c : Name) : Option Name :=
  [(``String.ofList, text), (``List.lengthTR, size), (``List.lengthTR ++ `_redArg, size)].lookup c

def isNil : IR.Expr → Bool
  | .ctor i _ => i.name == ``List.nil
  | _ => false

structure Pruned where
  used : Std.HashSet Nat := {}
  keep : Std.HashMap Nat (Array Bool) := {}

-- Not calls: an IO action may leave its result unread. Not `push`: it changes the Array it is given.
partial def prune (b : FnBody) : StateM Pruned FnBody := do
  let use (vs : Array VarId) := modify fun s => { s with used := vs.foldl (·.insert ·.idx) s.used }
  match b with
  | .vdecl x t e b =>
    let b ← prune b
    let pure := match e with
      | .fap c .. => c != push && (ruby? c).isSome
      | .ap .. => false
      | _ => true
    if pure && !(← get).used.contains x.idx then return b
    use (exprVars e)
    return .vdecl x t e b
  | .jdecl j ps v b =>
    let v ← prune v
    let keep := ps.map ((← get).used.contains ·.x.idx)
    modify fun s => { s with keep := s.keep.insert j.idx keep }
    return .jdecl j ((ps.zip keep).filterMap fun (p, k) => if k then some p else none) v (← prune b)
  | .jmp j ys =>
    let ys := (ys.zip ((← get).keep.getD j.idx #[])).filterMap fun (y, k) => if k then some y else none
    use (exprVars.args ys)
    return .jmp j ys
  | .case t x ty alts =>
    use #[x]
    return .case t x ty (← alts.mapM fun
      | .ctor i b => return .ctor i (← prune b)
      | .default b => return .default (← prune b))
  | b =>
    use (reads b)
    if b.isTerminal then return b else return b.setBody (← prune b.body)

inductive Kind where
  | cursor | builder | sharedFlag | number
  deriving BEq

structure State where
  next : Nat
  kinds : Std.HashMap Nat Kind := {}
  jumps : Std.HashMap Nat (Array (Option Kind) × Array (Array (Option Kind))) := {}
  onlyNumbers : Bool := true

abbrev M := StateT State Option

def fresh : M VarId := modifyGet fun s => (⟨s.next⟩, { s with next := s.next + 1 })

def kind? (x : VarId) : M (Option Kind) := return (← get).kinds[x.idx]?

def mark (x : VarId) (k : Kind) : M Unit := modify fun s => { s with kinds := s.kinds.insert x.idx k }

-- Not an index or an Array under construction: only the rewritten code knows what they stand for.
def free (vs : Array VarId) : M Unit := do
  for v in vs do guard (!(← kind? v) matches some .cursor | some .builder)

structure Target where
  f : Name
  name : Name
  walked : Nat
  built : Option Nat
  xs : VarId
  isNumber : IR.Expr → Bool

-- Not a list with other uses: only an index of `xs` stands for it, and nothing else can read that.
partial def body (g : Target) (b : FnBody) : M FnBody := do
  match b with
  | .vdecl x t e b =>
    match e with
    | .proj i c =>
      unless (← kind? c) == some .cursor do free #[c]; return .vdecl x t e (← body g b)
      mark x (if i == 0 then .number else .cursor)
      return .vdecl x t (if i == 0 then mkFap head #[.var g.xs, .var c] else mkFap tail #[.var c]) (← body g b)
    | .isShared c =>
      unless (← kind? c) == some .cursor do free #[c]; return .vdecl x t e (← body g b)
      -- Not the branch that writes to the constructor: there is none.
      mark x .sharedFlag
      return .vdecl x t (.lit (.num 1)) (← body g b)
    | .ctor i #[h, .var a] =>
      free (exprVars.args #[h])
      unless i.name == ``List.cons && (← kind? a) == some .builder do free #[a]; return .vdecl x t e (← body g b)
      let number ← match h with
        | .var h => (· == some .number) <$> kind? h
        | .erased => pure false
      unless number do modify ({ · with onlyNumbers := false })
      mark x .builder
      return .vdecl x t (mkFap push #[.var a, h]) (← body g b)
    | .fap f ys .. =>
      if f == g.f then
        let some (.var c) := ys[g.walked]? | failure
        guard ((← kind? c) == some .cursor)
        let mut rest := ys.set! g.walked .erased
        if let some m := g.built then
          let some (.var a) := ys[m]? | failure
          guard ((← kind? a) == some .builder && b matches .ret _ && reads b == #[x])
          rest := rest.set! m .erased
        free (exprVars.args rest)
        return .vdecl x t (mkFap g.name (ys.push (.var g.xs))) (← if g.built.isSome then pure b else body g b)
      if let some (.var a) := ys.back? then
        if (← kind? a) == some .builder then
          guard ([``List.reverse, ``List.reverse ++ `_redArg].contains f && b matches .ret _ && reads b == #[x])
          return .ret (.var a)
      free (exprVars e)
      if g.isNumber e then mark x .number
      return .vdecl x t e (← body g b)
    | _ =>
      free (exprVars e)
      if g.isNumber e then mark x .number
      return .vdecl x t e (← body g b)
  | .jdecl j ps v b =>
    -- Not `v` first: what its parameters stand for is known from the jumps.
    let b ← body g b
    let some (first, rest) := (← get).jumps[j.idx]? | return b
    for p in ps, k in first, i in [0:ps.size] do
      let others := rest.map (·[i]?.join)
      if others.all (· == k) then k.forM (mark p.x) else guard (!(others.push k).contains (some .builder))
    return .jdecl j ps (← body g v) b
  | .jmp j ys =>
    let ks ← ys.mapM fun
      | .var y => kind? y
      | .erased => pure none
    guard (!ks.contains (some .cursor))
    modify fun s => { s with jumps := s.jumps.alter j.idx fun
      | some (first, rest) => some (first, rest.push ks)
      | none => some (ks, #[]) }
    return b
  | .case t x ty alts =>
    let k ← kind? x
    if k == some .sharedFlag then
      let some alt := alts.find? (fun | .ctor i _ => i.cidx == 1 | .default _ => true) | failure
      return ← body g alt.body
    let alts ← alts.mapM fun
      | .ctor i b => do
        unless k == some .cursor && i.name == ``List.nil do return .ctor i (← body g b)
        -- Not the index: at the end of the Array it stands for the empty list, which may be returned.
        let y ← fresh
        return .ctor i (.vdecl y .tobject (.ctor i #[]) (← body g (b.replaceVar x y)))
      | .default b => return .default (← body g b)
    unless k == some .cursor do free #[x]; return .case t x ty alts
    let y ← fresh
    return .vdecl y .uint8 (mkFap more #[.var g.xs, .var x]) (.case t y .uint8 alts)
  | .inc x _ _ _ b' | .dec x _ _ _ b' =>
    match ← kind? x with
    | some .cursor => body g b'
    | some .builder => guard (b matches .dec ..); body g b'
    | _ => return b.setBody (← body g b')
  | b =>
    guard (g.built.isNone || !b matches .ret _)
    free (reads b)
    if b.isTerminal then return b else return b.setBody (← body g b.body)

def isNumber (env : Environment) : IR.Expr → Bool
  | .box .. | .lit (.num _) => true
  | .fap c .. => match findEnvDecl env c with
    -- Not by name alone: an `@[export]` function of the program may be called `my_to_nat` and give an Array.
    | some (.extern f _ _ ext) => numberExtern (externName f ext) && (Prelude.find? (externName f ext)).isSome
    | _ => false
  | _ => false

structure Callee where
  decl : Decl
  built : Option Nat
  onlyNumbers : Bool

-- Not in Ruby alone: as IR, the function goes through the same steps as any other.
def callee? (env : Environment) (isCode : Name → Bool) (f : Name) (walked : Nat) (built : Option Nat) :
    Option Callee := do
  let .fdecl _ ps t b info ← findEnvDecl env f | none
  let p ← ps[walked]?
  let name := f.str (s!"_walk_{walked}" ++ (built.map (s!"_{·}")).getD "")
  guard (isCode f && (findEnvDecl env name).isNone)
  let xs : VarId := ⟨freshVar ps b⟩
  let mut kinds : Std.HashMap Nat Kind := { (p.x.idx, .cursor) }
  if let some m := built then
    let a ← ps[m]?
    guard !a.borrow
    kinds := kinds.insert a.x.idx .builder
  let (b, s) ← (body { f, name, walked, built, xs, isNumber := isNumber env } b).run { next := xs.idx + 1, kinds }
  let decl := .fdecl name (ps.push { x := xs, borrow := true, ty := .object }) t ((prune b).run' {}).run info
  return { decl, built, onlyNumbers := s.onlyNumbers }

abbrev Callees := Std.HashMap Name Decl

structure Caller where
  next : Nat
  callees : Callees := {}
  -- Not the variables alone: only an Array of numbers can be walked again.
  arrays : Std.HashMap Nat Bool := {}

abbrev Find := Name → Nat → Option Nat → Option Callee

partial def nils : FnBody → Std.HashSet Nat → Std.HashSet Nat
  | .vdecl x _ e b, s => nils b (if isNil e then s.insert x.idx else s)
  | .jdecl _ _ v b, s => nils b (nils v s)
  | .case _ _ _ alts, s => alts.foldl (fun s alt => nils alt.body s) s
  | b, s => if b.isTerminal then s else nils b.body s

-- Not a list used elsewhere too: it would be built all the same.
partial def useArray (find : Find) (isNil : VarId → Bool) (x start : VarId) (numbers : Bool) (b : FnBody) :
    StateT Caller Option FnBody := do
  let go := useArray find isNil x start numbers
  match b with
  | .vdecl y t e b =>
    unless (exprVars e).contains x do return .vdecl y t e (← go b)
    let .fap f ys .. := e | failure
    -- Not `length` of other elements: dropping the list would release them, and dropping an Array does not.
    if let some r := reader? f then if numbers || r == text then return .vdecl y t (mkFap r #[.var x]) (← go b)
    -- Not other elements: the rewritten function does not count who holds the ones it reads.
    guard (numbers && (exprVars e).toList.count x == 1)
    let some k := ys.findIdx? (· == .var x) | failure
    let accs := (List.range ys.size).filter fun m => ys[m]! matches .var _ && (exprVars.args #[ys[m]!]).all isNil
    let some c := (accs.map some ++ [none]).findSome? (find f k) | failure
    modify fun s => { s with callees := s.callees.insert c.decl.name c.decl }
    let ys := (ys.set! k (.var start)).push (.var x)
    let some m := c.built | return .vdecl y t (mkFap c.decl.name ys) (← go b)
    let z : VarId := ⟨(← get).next⟩
    modify fun s => { s with next := s.next + 1, arrays := s.arrays.insert y.idx c.onlyNumbers }
    return .vdecl z .object (mkFap empty #[]) (.vdecl y t (mkFap c.decl.name (ys.set! m (.var z))) (← go b))
  | .jdecl j ps v b => return .jdecl j ps (← go v) (← go b)
  | .case t y ty alts =>
    guard (x != y)
    return .case t y ty (← alts.mapM fun
      | .ctor i b => return .ctor i (← go b)
      | .default b => return .default (← go b))
  | .inc y _ _ _ b' | .dec y _ _ _ b' => if y == x then go b' else return b.setBody (← go b')
  | b =>
    guard (!(reads b).contains x)
    if b.isTerminal then return b else return b.setBody (← go b.body)

partial def callers (find : Find) (isNil : VarId → Bool) (b : FnBody) : StateM Caller FnBody := do
  match b with
  | .vdecl x t e b =>
    let s ← get
    let built := s.arrays[x.idx]?
    let array? := match e with
      | .fap ``String.toListImpl ys .. => some (mkFap chars ys, true)
      | _ => built.map (e, ·)
    let some (array, numbers) := array? | return .vdecl x t e (← callers find isNil b)
    let y : VarId := ⟨s.next⟩
    let s := { s with next := s.next + 1 }
    if let some (b, s) := (useArray find isNil x y numbers b).run s then
      set s
      return .vdecl x t array (.vdecl y .tagged (.lit (.num 0)) (← callers find isNil b))
    unless built.isSome do return .vdecl x t e (← callers find isNil b)
    set s
    return .vdecl y .object array (.vdecl x t (mkFap list #[.var y]) (← callers find isNil b))
  | .jdecl j ps v b => return .jdecl j ps (← callers find isNil v) (← callers find isNil b)
  | .case t x ty alts => return .case t x ty (← alts.mapM fun
    | .ctor i b => return .ctor i (← callers find isNil b)
    | .default b => return .default (← callers find isNil b))
  | b => if b.isTerminal then return b else return b.setBody (← callers find isNil b.body)

end Walk

-- Not `String.toList` where the list is only read from front to back: a constructor per character took nine
-- tenths of the time. Those functions get a copy that reads an Array of code points by index, and one that builds
-- a list back to front (`filter`, `map`) pushes to an Array instead.
def walkChars (env : Environment) (isCode : Name → Bool) (d : Decl) : Decl × Walk.Callees :=
  match d with
  | .fdecl f xs t b info =>
    let nils := Walk.nils b {}
    let (b', s) := (Walk.callers (Walk.callee? env isCode) (nils.contains ·.idx) b).run { next := Walk.freshVar xs b }
    -- Not `prune` on every function: only this rewrite leaves variables unread.
    (.fdecl f xs t (if s.next == Walk.freshVar xs b then b else ((Walk.prune b').run' {}).run) info, s.callees)
  | d => (d, {})

end Lydite
