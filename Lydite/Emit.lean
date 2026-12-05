import Lean.Compiler.IR
import Lydite.Prelude

open Lean IR

namespace Lydite

def version := "0.1.0"

def methodName (n : Name) : String := n.mangle

def varName (x : VarId) : String := s!"x_{x.idx}"

def argStr : Arg → String
  | .var x => varName x
  | .erased => "nil"

def argsStr (ys : Array Arg) : String := ", ".intercalate (ys.map argStr).toList

def externName (f : Name) (ext : ExternAttrData) : String :=
  match getExternEntryFor ext `c with
  | some (.standard _ n) => n
  | _ => "lydite_" ++ f.mangle ""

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
  | .vdecl x _ (.fap c _) (.ret (.var r)) => c == self && r == x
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

abbrev EmitM := ReaderT Ctx (Except String)

def unsupported {α : Type} (what : String) : EmitM α := do
  throw s!"`{(← read).self}` uses {what}, which Lydite does not compile yet"

def callStr (c : Name) (ys : Array Arg) : EmitM String := do
  match (← read).decls.get? c with
  | some (.extern f ps _ ext) =>
    -- Not passing erased args: externs take only relevant params, as in EmitC.
    let ys := (ps.zip ys).filter (fun (p, _) => !p.ty.isErased) |>.map (·.2)
    let some tmpl := Prelude.externs.lookup (externName f ext) | throw s!"`{c}` was not collected"
    return expandExternPattern tmpl (ys.map argStr).toList
  | some (.fdecl ..) => return s!"{methodName c}({argsStr ys})"
  | none => throw s!"`{c}` was not collected"

def exprStr : IR.Expr → EmitM String
  | .fap c ys => callStr c ys
  | .box _ x | .unbox x => return varName x
  | .lit (.num n) => return toString n
  | .lit (.str _) => unsupported "a String literal"
  | .ctor .. | .reset .. | .reuse .. => unsupported "a constructor"
  | .proj .. | .uproj .. | .sproj .. => unsupported "a field projection"
  | .pap .. | .ap .. => unsupported "a closure"
  | .isShared _ => unsupported "`isShared`"

def pad (ind : Nat) : String := "".pushn ' ' ind

def assignParams (ind : Nat) (xs : Array Param) (ys : Array Arg) : String :=
  if xs.isEmpty then ""
  else s!"{pad ind}{", ".intercalate (xs.map (varName ·.x)).toList} = {argsStr ys}\n"

-- Not plain `String.quote`: Ruby interpolates `#{` inside double quotes.
def rubyStr (s : String) : String := s.quote.replace "#" "\\#"

def retStr (ind : Nat) (v : String) : EmitM String := do
  return if (← read).loop then s!"{pad ind}return {v}\n" else s!"{pad ind}{v}\n"

partial def emitBody (ind : Nat) : FnBody → EmitM String
  | .vdecl x _ (.fap c ys) (.ret (.var r)) => do
    let ctx ← read
    if ctx.loop && c == ctx.self && r == x then
      let restart := if ctx.states.isEmpty then "" else s!"{pad ind}state = 0\n"
      return assignParams ind ctx.params ys ++ restart ++ s!"{pad ind}next\n"
    if r == x then return ← retStr ind (← callStr c ys)
    return s!"{pad ind}{varName x} = {← callStr c ys}\n" ++ (← retStr ind (varName r))
  | .vdecl x _ e b => do
    return s!"{pad ind}{varName x} = {← exprStr e}\n" ++ (← emitBody ind b)
  | .jdecl _ _ _ b => emitBody ind b
  -- Not tracking reference counts: Ruby's GC frees, and nothing is updated in place yet.
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => emitBody ind b
  | .case _ x ty alts => do
    unless ty.isScalar do unsupported "`case` on a constructor"
    let mut out := s!"{pad ind}case {varName x}\n"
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
  | .set .. | .setTag .. | .uset .. | .sset .. => unsupported "a constructor update"
  | .unreachable => do
    return s!"{pad ind}raise {rubyStr s!"lydite: unreachable code in {(← read).self}"}\n"

def paramList (xs : Array Param) : String := ", ".intercalate (xs.map (varName ·.x)).toList

def emitFn (decls : Std.HashMap Name Decl) (name : String) (f : Name) (xs : Array Param) (body : FnBody) :
    Except String String := do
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
  let ctx : Ctx := { decls, self := f, params := xs, loop, inlined, states }
  let run (ind : Nat) (b : FnBody) := (emitBody ind b).run ctx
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

def emitDecl (decls : Std.HashMap Name Decl) : Decl → Except String String
  | .extern .. => return ""
  | .fdecl f xs _ body _ => do
    let m := methodName f
    if !xs.isEmpty then return ← emitFn decls m f xs body
    -- Not caching inside the init method: a `return` there would skip the store.
    return s!"  def {m}\n    @{m} ||= init_{m}\n  end\n\n" ++ (← emitFn decls s!"init_{m}" f xs body)

def checkExterns (decls : Array Decl) : Except String Unit := do
  let missing := decls.filterMap fun
    | .extern f _ _ ext =>
      let n := externName f ext
      if (Prelude.externs.lookup n).isSome then none else some s!"{n} (for `{f}`)"
    | _ => none
  unless missing.isEmpty do
    throw s!"unsupported externs: {", ".intercalate missing.toList}"

def rubyModuleName (mod : Name) : Except String String := do
  let parts := mod.components.map (·.toString)
  for p in parts do
    unless p.front.isUpper do
      throw s!"module `{mod}`: `{p}` must start with an uppercase letter to name a Ruby module"
  return "::".intercalate parts

def emitModule (mod : Name) (roots : Array Name) (decls : Array Decl) : Except String String := do
  checkExterns decls
  let table := decls.foldl (fun m d => m.insert d.name d) ({} : Std.HashMap Name Decl)
  let irHash := hash (decls.map (toString <| format ·)).toList
  let entries := roots.toList.map fun r => s!"    \"{r}\" => :{methodName r},\n"
  let mut out := s!"# Generated by Lydite {version} from {mod} (ir: {String.ofList (Nat.toDigits 16 irHash.toNat)}). Do not edit.\n"
  out := out ++ "# frozen_string_literal: true\n\n"
  out := out ++ s!"module {← rubyModuleName mod}\n  extend self\n\n"
  out := out ++ "  ENTRYPOINTS = {\n" ++ String.join entries ++ "  }.freeze\n"
  for d in decls do
    let s ← emitDecl table d
    if !s.isEmpty then out := out ++ "\n" ++ s
  return out ++ "end\n"

end Lydite
