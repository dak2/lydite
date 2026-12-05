import Lean.Compiler.IR

open Lean IR

namespace Lydite

def version := "0.1.0"

def methodName (n : Name) : String := n.mangle

def rubyString (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      -- Not left bare: `#{` would interpolate.
      | '#' => "\\#"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | c => if c.toNat < 0x20 || c.toNat == 0x7f then s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}" else c.toString
  return out ++ "\""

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

partial def loopJoinPoints (counts : Std.HashMap Nat Nat) :
    FnBody → Array (JoinPointId × Array Param × FnBody) → Array (JoinPointId × Array Param × FnBody)
  | .jdecl j xs v b, acc =>
    let acc := if counts.getD j.idx 0 ≥ 2 then acc.push (j, xs, v) else acc
    loopJoinPoints counts b (loopJoinPoints counts v acc)
  | .case _ _ _ alts, acc => alts.foldl (fun acc alt => loopJoinPoints counts alt.body acc) acc
  | b, acc => if b.isTerminal then acc else loopJoinPoints counts b.body acc

structure Ctx where
  decls : Std.HashMap Name Decl
  self : Name
  params : Array Param
  counts : Std.HashMap Nat Nat
  loop : Bool
  states : Std.HashMap Nat (Nat × Array Param)

abbrev EmitM := StateT (Std.HashMap Nat (Array Param × FnBody)) (ReaderT Ctx (Except String))

def scalarKey (slot offset : Nat) : Nat := slot * 8 + offset

def externName (f : Name) (ext : ExternAttrData) : String :=
  match getExternEntryFor ext `c with
  | some (.standard _ n) => n
  | _ => "lydite_" ++ f.mangle ""

def callStr (c : Name) (ys : Array Arg) : EmitM String := do
  match (← read).decls.get? c with
  | some (.extern f ps _ ext) =>
    -- Not passing erased args: externs take only relevant params, as in EmitC.
    let ys := (ps.zip ys).filter (fun (p, _) => !p.ty.isErased) |>.map (·.2)
    return s!"R.{externName f ext}({argsStr ys})"
  | some _ => return s!"{methodName c}({argsStr ys})"
  | none => throw s!"`{c}` was not collected"

def arity (c : Name) : EmitM Nat := do
  match (← read).decls.get? c with
  | some d => return d.params.size
  | none => throw s!"`{c}` was not collected"

def exprStr : IR.Expr → EmitM String
  | .ctor i ys =>
    if i.isScalar && ys.isEmpty then return toString i.cidx
    else return s!"R::Ctor.new({i.cidx}, [{argsStr ys}])"
  -- Not reusing cells: `isShared` is always 1, so the reset/reuse pair just allocates.
  | .reset _ _ => return "nil"
  | .reuse _ i _ ys => return s!"R::Ctor.new({i.cidx}, [{argsStr ys}])"
  | .proj i x => return s!"{varName x}.objs[{i}]"
  | .uproj i x => return s!"{varName x}.scalars[{scalarKey i 0}]"
  | .sproj n o x => return s!"{varName x}.scalars[{scalarKey n o}]"
  | .fap c ys => callStr c ys
  | .pap c ys => do
    let target ← match (← read).decls.get? c with
      | some (.extern f _ _ ext) => pure s!"R.method(:{externName f ext})"
      | _ => pure s!"method(:{methodName c})"
    return s!"R::Closure.new({target}, {← arity c}, [{argsStr ys}])"
  | .ap x ys => return s!"R.apply({varName x}, {argsStr ys})"
  | .box _ x | .unbox x => return varName x
  | .lit (.num n) => return toString n
  | .lit (.str s) => return rubyString s
  -- Not tracking reference counts: every value counts as shared.
  | .isShared _ => return "1"

def pad (ind : Nat) : String := "".pushn ' ' ind

def assignParams (ind : Nat) (xs : Array Param) (ys : Array Arg) : String :=
  if xs.isEmpty then ""
  else s!"{pad ind}{", ".intercalate (xs.map (varName ·.x)).toList} = {argsStr ys}\n"

def isScalarType (ty : IRType) : Bool := ty.isScalar

partial def emitBody (ind : Nat) : FnBody → EmitM String
  | .vdecl x _ (.fap c ys) (.ret (.var r)) => do
    let ctx ← read
    if ctx.loop && c == ctx.self && r == x then
      let restart := if ctx.states.isEmpty then "" else s!"{pad ind}state = 0\n"
      return assignParams ind ctx.params ys ++ restart ++ s!"{pad ind}next\n"
    return s!"{pad ind}return {← callStr c ys}\n"
  | .vdecl x _ e b => do
    return s!"{pad ind}{varName x} = {← exprStr e}\n" ++ (← emitBody ind b)
  | .jdecl j xs v b => do
    if (← read).counts.getD j.idx 0 == 1 then
      modify (·.insert j.idx (xs, v))
    emitBody ind b
  | .set x i y b => return s!"{pad ind}{varName x}.objs[{i}] = {argStr y}\n" ++ (← emitBody ind b)
  | .setTag x c b => return s!"{pad ind}{varName x}.tag = {c}\n" ++ (← emitBody ind b)
  | .uset x i y b => return s!"{pad ind}{varName x}.scalars[{scalarKey i 0}] = {varName y}\n" ++ (← emitBody ind b)
  | .sset x i o y _ b => return s!"{pad ind}{varName x}.scalars[{scalarKey i o}] = {varName y}\n" ++ (← emitBody ind b)
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => emitBody ind b
  | .case _ x ty alts => do
    let scrut := if isScalarType ty then varName x else s!"R.tag({varName x})"
    let mut out := s!"{pad ind}case {scrut}\n"
    for alt in alts do
      match alt with
      | .ctor i b => out := out ++ s!"{pad ind}when {i.cidx}\n" ++ (← emitBody (ind + 2) b)
      | .default b => out := out ++ s!"{pad ind}else\n" ++ (← emitBody (ind + 2) b)
    return out ++ s!"{pad ind}end\n"
  | .ret a => return s!"{pad ind}return {argStr a}\n"
  | .jmp j ys => do
    match (← read).states.get? j.idx with
    | some (k, xs) =>
      return assignParams ind xs ys ++ s!"{pad ind}state = {k}\n{pad ind}next\n"
    | none =>
      let some (xs, v) := (← get).get? j.idx | throw s!"unknown join point block_{j.idx}"
      return assignParams ind xs ys ++ (← emitBody ind v)
  | .unreachable => return s!"{pad ind}raise R::Unreachable\n"

partial def hasSelfTailCall (self : Name) : FnBody → Bool
  | .vdecl x _ (.fap c _) (.ret (.var r)) => c == self && r == x
  | .jdecl _ _ v b => hasSelfTailCall self v || hasSelfTailCall self b
  | .case _ _ _ alts => alts.any (hasSelfTailCall self ·.body)
  | b => !b.isTerminal && hasSelfTailCall self b.body

def paramList (xs : Array Param) : String := ", ".intercalate (xs.map (varName ·.x)).toList

def emitFn (decls : Std.HashMap Name Decl) (f : Name) (xs : Array Param) (body : FnBody) : Except String String := do
  let counts := jumpCounts body {}
  let jps := loopJoinPoints counts body #[]
  let loop := !jps.isEmpty || (!xs.isEmpty && hasSelfTailCall f body)
  let states := jps.foldl (init := ({}, 1)) (fun (m, k) (j, ps, _) => (m.insert j.idx (k, ps), k + 1)) |>.1
  let ctx : Ctx := { decls, self := f, params := xs, counts, loop, states }
  let run (ind : Nat) (b : FnBody) := (emitBody ind b).run' {} |>.run ctx
  let name := if xs.isEmpty then s!"init_{methodName f}" else methodName f
  let header := if xs.isEmpty then s!"  def {name}\n" else s!"  def {name}({paramList xs})\n"
  if !loop then
    return header ++ (← run 4 body) ++ "  end\n"
  if jps.isEmpty then
    return header ++ "    while true\n" ++ (← run 6 body) ++ "    end\n  end\n"
  let mut out := header ++ "    state = 0\n    while true\n      case state\n      when 0\n" ++ (← run 8 body)
  for (j, _, v) in jps do
    out := out ++ s!"      when {(states.get! j.idx).1}\n" ++ (← run 8 v)
  return out ++ "      end\n    end\n  end\n"

def emitDecl (decls : Std.HashMap Name Decl) : Decl → Except String String
  | .extern .. => return ""
  | .fdecl f xs _ body _ => do
    let fn ← emitFn decls f xs body
    if !xs.isEmpty then return fn
    -- Not caching in the init method: an early `return` would skip the store.
    let m := methodName f
    return s!"  def {m}\n    @{m} ||= init_{m}\n  end\n\n" ++ fn

def externsOf (decls : Array Decl) : Array String :=
  decls.filterMap fun
    | .extern f _ _ ext => some (externName f ext)
    | _ => none

def emitModule (source : Name) (rubyModule : String) (roots : Array Name) (decls : Array Decl) : Except String String := do
  let table := decls.foldl (fun m d => m.insert d.name d) ({} : Std.HashMap Name Decl)
  let irHash := hash (decls.map (toString <| format ·)).toList
  let mut out := s!"# Generated by lydite {version} from {source} (ir: {String.ofList (Nat.toDigits 16 irHash.toNat)}). Do not edit.\n"
  out := out ++ "# frozen_string_literal: true\n\nrequire \"lydite/runtime\"\n\n"
  out := out ++ s!"module Lydite::Generated::{rubyModule}\n  extend self\n\n  R = Lydite::Runtime\n"
  let externs := (externsOf decls).toList.eraseDups.map (":" ++ ·)
  out := out ++ s!"  R.require_externs!({", ".intercalate externs})\n\n"
  let entries := roots.toList.map fun r => s!"    {rubyString r.toString} => :{methodName r},\n"
  out := out ++ "  ENTRYPOINTS = {\n" ++ String.join entries ++ "  }.freeze\n"
  for d in decls do
    let s ← emitDecl table d
    if !s.isEmpty then out := out ++ "\n" ++ s
  return out ++ "end\n"
