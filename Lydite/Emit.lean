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

structure Ctx where
  decls : Std.HashMap Name Decl
  self : Name
  params : Array Param
  loop : Bool
  inlined : Std.HashMap Nat (Array Param × FnBody)
  states : Std.HashMap Nat (Nat × Array Param)
  -- Not counted: a number never has a holder count in Ruby.
  numbers : Std.HashSet Nat := {}

abbrev FnM := StateT (List Helper) (Except String)

abbrev EmitM := ReaderT Ctx FnM

def need (h : Helper) : EmitM Unit :=
  modify fun hs => if hs.contains h then hs else h :: hs

def callStr (c : Name) (ys : Array Arg) : EmitM String := do
  match (← read).decls.get? c with
  | some (.extern f ps _ ext) =>
    -- Not passing erased args: externs take only relevant params, as in EmitC.
    let ys := (ps.zip ys).filter (fun (p, _) => !p.ty.isErased) |>.map (·.2)
    let n := externName f ext
    let some e := Prelude.find? n | throw s!"`{c}` was not collected"
    for h in e.helpers do need h
    return expandExternPattern e.ruby (ys.map argStr).toList
  | some (.fdecl ..) => return s!"{methodName c}({argsStr ys})"
  | none => throw s!"`{c}` was not collected"

def ctorStr (i : CtorInfo) (ys : Array Arg) : EmitM String := do
  need .ctor
  return newCtor (toString i.cidx) (ys.map argStr).toList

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
    return s!"Lydite::Closure.new(method(:{methodName c}), {d.params.size}, [{argsStr ys}])"
  | .ap x ys => do
    need .apply
    let n := if ys.size ≤ 2 then toString ys.size else ""
    return s!"Lydite.apply{n}({varName x}, {argsStr ys})"
  -- Not `Lydite.shared?`: only a constructor is reset, and this check runs on every loop turn.
  | .isShared x => return s!"({varName x}.rc != 1 ? 1 : 0)"

def pad (ind : Nat) : String := "".pushn ' ' ind

def assignParams (ind : Nat) (xs : Array Param) (ys : Array Arg) : String :=
  if xs.isEmpty then ""
  else s!"{pad ind}{", ".intercalate (xs.map (varName ·.x)).toList} = {argsStr ys}\n"

def retStr (ind : Nat) (v : String) : EmitM String := do
  return if (← read).loop then s!"{pad ind}return {v}\n" else s!"{pad ind}{v}\n"

-- Not a call for a small number: IR marks a value that may be one, and loops count with them.
def skipScalar (mayBeScalar : Bool) (x : VarId) : String :=
  if mayBeScalar then s!" unless ::Integer === {varName x}" else ""

-- Not any later `dec`: between the projection and the `dec` nothing else may see the constructor.
partial def dropsNext (p : VarId) : FnBody → Bool
  | .dec q _ _ _ b => q == p || dropsNext p b
  | .inc q _ _ _ b => q != p && dropsNext p b
  | .vdecl _ _ (.proj ..) b => dropsNext p b
  | _ => false

partial def emitBody (ind : Nat) : FnBody → EmitM String
  | .vdecl x _ (.fap c ys ..) (.ret (.var r)) => do
    let ctx ← read
    if ctx.loop && c == ctx.self && r == x then
      let restart := if ctx.states.isEmpty then "" else s!"{pad ind}state = 0\n"
      return assignParams ind ctx.params ys ++ restart ++ s!"{pad ind}next\n"
    if r == x then return ← retStr ind (← callStr c ys)
    return s!"{pad ind}{varName x} = {← callStr c ys}\n" ++ (← retStr ind (varName r))
  | .vdecl x _ (.proj i p) (.inc y 1 c q b) => do
    if x == y && dropsNext p b then
      need .rc
      return s!"{pad ind}{varName x} = Lydite.take({fieldOf (varName p) i}, {varName p})\n" ++ (← emitBody ind b)
    return s!"{pad ind}{varName x} = {← exprStr (.proj i p)}\n" ++ (← emitBody ind (.inc y 1 c q b))
  | .vdecl x _ e b => do
    return s!"{pad ind}{varName x} = {← exprStr e}\n" ++ (← emitBody ind b)
  | .jdecl _ _ _ b => emitBody ind b
  | .inc x n c _ b => do
    if (← read).numbers.contains x.idx then return ← emitBody ind b
    need .rc
    let more := if n == 1 then "" else s!", {n}"
    return s!"{pad ind}Lydite.inc({varName x}{more}){skipScalar c x}\n" ++ (← emitBody ind b)
  | .dec x n c _ b => do
    if (← read).numbers.contains x.idx then return ← emitBody ind b
    need .rc
    return String.join (List.replicate n s!"{pad ind}Lydite.dec({varName x}){skipScalar c x}\n") ++ (← emitBody ind b)
  | .del _ b => emitBody ind b
  | .case _ x ty alts => do
    let scrut ← if ty.isScalar then pure (varName x) else do need .tag; pure s!"Lydite.tag({varName x})"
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

partial def numbers (decls : Std.HashMap Name Decl) (b : FnBody) (s : Std.HashSet Nat := {}) : Std.HashSet Nat :=
  match b with
  | .vdecl x _ e b =>
    let num := match e with
      | .lit (.num _) => true
      | .fap c .. => match decls.get? c with
        | some (.extern f _ _ ext) => numberExtern (externName f ext)
        | _ => false
      | _ => false
    numbers decls b (if num then s.insert x.idx else s)
  | .jdecl _ _ v b => numbers decls b (numbers decls v s)
  | .case _ _ _ alts => alts.foldl (fun s a => numbers decls a.body s) s
  | b => if b.isTerminal then s else numbers decls b.body s

def emitFn (decls : Std.HashMap Name Decl) (name : String) (f : Name) (xs : Array Param) (body : FnBody) :
    FnM String := do
  let counts := jumpCounts body {}
  let jps := (joinPoints body #[]).filter (counts.contains ·.1.idx)
  let shared := jps.any (counts.getD ·.1.idx 0 ≥ 2)
  let loop := shared || (!xs.isEmpty && hasSelfTailCall f body)
  let mut inlined := {}
  let mut states := {}
  for (j, ps, v) in jps, k in [1:jps.size + 1] do
    if inlined.contains j.idx || states.contains j.idx then throw s!"`{f}` reuses join point block_{j.idx}"
    -- Not inlining single-use join points beside shared ones: the inlined body could land after
    -- a `when` block that reads its variables, and Ruby resolves locals in text order.
    if shared then states := states.insert j.idx (k, ps) else inlined := inlined.insert j.idx (ps, v)
  let ctx : Ctx := { decls, self := f, params := xs, loop, inlined, states, numbers := numbers decls body }
  let run (ind : Nat) (b : FnBody) : FnM String := (emitBody ind b).run ctx
  let header := if xs.isEmpty then s!"  def {name}\n" else s!"  def {name}({paramList xs})\n"
  if !loop then
    return header ++ (← run 4 body) ++ "  end\n"
  if !shared then
    return header ++ "    while true\n" ++ (← run 6 body) ++ "    end\n  end\n"
  -- Not assigning params only at jumps: a jump can follow the block that reads them, and Ruby
  -- resolves locals in text order.
  let params := jps.flatMap (·.2.1) |>.map (varName ·.x)
  let declare := if params.isEmpty then "" else s!"    {" = ".intercalate params.toList} = nil\n"
  let mut out := header ++ "    state = 0\n" ++ declare ++ "    while true\n      case state\n      when 0\n" ++ (← run 8 body)
  for (_, _, v) in jps, k in [1:jps.size + 1] do
    out := out ++ s!"      when {k}\n" ++ (← run 8 v)
  return out ++ "      end\n    end\n  end\n"

-- Not left to the caller: the Lean code it replaces consumes its owned arguments.
def native (m : String) (xs : Array Param) (call : String) (consumes : Bool) (guard := "") : FnM String := do
  let owned := xs.filter (fun p => !consumes && p.ty.isObj && !p.borrow) |>.map fun p => s!"    Lydite.dec({varName p.x}) unless ::Integer === {varName p.x}\n"
  unless owned.isEmpty do modify fun hs => if hs.contains .rc then hs else .rc :: hs
  let dec := String.join owned.toList
  let body := if dec.isEmpty then s!"    {call}\n" else s!"    r = {call}\n{dec}    r\n"
  return s!"  def {m}({paramList xs})\n" ++ guard ++ body ++ "  end\n"

def emitDecl (decls : Std.HashMap Name Decl) (inits : Name → Option Name) (specs : NameMap SpecCall) : Decl → FnM String
  | .extern .. => return ""
  | .fdecl f xs _ body _ => do
    let m := methodName f
    -- Not at load: a failing initializer would break `require`; it runs on first use instead.
    if let some i := inits f then
      modify fun hs => [Helper.once, .persist].foldl (fun hs h => if hs.contains h then hs else h :: hs) hs
      -- Not `||=`: two threads could both run the initializer, and a `false` value would rerun it.
      return s!"  def {m}\n    return @{m} if defined?(@{m})\n\n    Lydite.once do\n      next @{m} if defined?(@{m})\n\n      r = {methodName i}(nil)\n      raise ::IOError, {methodName ``IO.Error.toString}(r.f0) if r.tag == 1\n\n      @{m} = Lydite.persist(r.f0)\n    end\n  end\n"
    if let some c := specs.find? f then
      for h in c.helpers do modify fun hs => if hs.contains h then hs else h :: hs
      return ← native m xs c.ruby false
    if let some i := Prelude.findIntrinsic? f then
      for h in i.helpers do modify fun hs => if hs.contains h then hs else h :: hs
      let args := (xs.map (varName ·.x)).toList
      let call := expandExternPattern i.ruby args
      let some g := i.guard | return ← native m xs call i.consumes
      -- Not a plain suffix: mangling turns a declaration `x_lean` into `x__lean`, but never ends in `!`.
      let lean := s!"{m}_lean!"
      let fallback := s!"    return {lean}({", ".intercalate args}) unless {expandExternPattern g args}\n\n"
      return (← native m xs call i.consumes fallback) ++ "\n" ++ (← emitFn decls lean f xs body)
    if !xs.isEmpty then return ← emitFn decls m f xs body
    -- Not caching inside the init method: a `return` there would skip the store.
    modify fun hs => if hs.contains .persist then hs else .persist :: hs
    return s!"  def {m}\n    @{m} ||= Lydite.persist(init_{m})\n  end\n\n" ++ (← emitFn decls s!"init_{m}" f xs body)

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
    let (s, hs) ← (emitDecl table inits specs d).run helpers
    helpers := hs
    if !s.isEmpty then fns := fns ++ "\n" ++ s
  let lib := Helper.emit helpers
  if !lib.isEmpty then out := out ++ "\n" ++ lib
  return out ++ fns ++ "end\n"

end Lydite
