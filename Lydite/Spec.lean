import Lean.Compiler.IR
import Lean.Compiler.LCNF.Specialize
import Lydite.Prelude
import Lydite.Public

open Lean IR

namespace Lydite

structure SpecCall where
  ruby : String
  helpers : List Helper

-- Not `Specialize.CacheEntry`: Lean 4.38 removes it.
structure SpecKey where
  key : Lean.Expr
  declName : Name

-- Not `specCacheExt` by name: Lean keeps it private, so it is looked up in the extension registry.
unsafe def specKeys (env : Environment) : IO (NameMap Lean.Expr) := do
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString.endsWith "Specialize.specCacheExt")
    | return {}
  let mut m := {}
  for i in [0:env.header.moduleNames.size] do
    let es : Array SpecKey := unsafeCast (ext.getModuleEntries env i)
    for e in es do m := m.insert e.declName e.key
  return m

partial def lambdaBody (n : Nat) : Lean.Expr → Nat × Lean.Expr
  | .lam _ _ b _ => lambdaBody (n + 1) b
  | e => (n, e)

-- Not any argument as the pattern: only a parameter or a String literal has a Ruby spelling.
def specPattern (binders : Nat) (args : Array Lean.Expr) : Option (String × Sum Nat String) := do
  let (wrap, a) ← Prelude.searchers.findSome? fun (inst, wrap) =>
    args.findSome? fun a => if a.getAppFn.constName? == some inst && a.getAppNumArgs > 0 then some (wrap, a.appArg!) else none
  match a with
  | .bvar i => guard (i < binders); return (wrap, .inl (binders - 1 - i))
  | .lit (.strVal s) => return (wrap, .inr (rubyStr s))
  | _ => none

-- Not matched by name: a specialization is named after its caller, so its cache key says what it is.
def specCall (env : Environment) (keys : NameMap Lean.Expr) (n : Name) : Option SpecCall := do
  let (full, reduced) := match n with
    | .str p "_redArg" => (p, true)
    | _ => (n, false)
  let key ← keys.find? full
  -- Not replacing `S` when it has a `_redArg`: `S` only forwards to it.
  if !reduced && (findEnvDecl env (full ++ `_redArg)).isSome then none
  let (binders, body) := lambdaBody 0 key
  let .const f _ := body.getAppFn | none
  let i ← Prelude.specIntrinsics.find? (·.decl == f)
  guard <| i.insts.all fun inst => body.getAppArgs.any (·.constName? == some inst)
  let mono ← Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt full
  let .fdecl _ ps _ fullBody _ ← findEnvDecl env full | none
  guard (ps.size == mono.params.size)
  let .fdecl _ leaf _ _ _ ← findEnvDecl env n | none
  let var (k : Nat) : Option String := do
    let x := (← ps[k]?).x
    if !reduced then return s!"x_{x.idx}"
    let .vdecl r _ (.fap g ys ..) (.ret (.var r')) := fullBody | none
    guard (g == n && r == r')
    let j ← ys.findIdx? (· == .var x)
    return s!"x_{(← leaf[j]?).x.idx}"
  -- Not a parameter by name alone: a key binder can share its name with a parameter after it.
  let param (name : String) (ty : Name) : Option String := do
    let k ← (List.range mono.params.size).find? fun k =>
      k ≥ binders && (mono.params[k]!.binderName.toString == name)
    guard (mono.params[k]!.type.constName? == some ty)
    var k
  let args ← i.params.mapM fun (name, ty) => param name ty
  let (wrap, p) ← specPattern binders body.getAppArgs
  let pat ← match p with
    | .inl k => var k
    | .inr lit => some lit
  let pat := expandExternPattern wrap [pat]
  return { ruby := expandExternPattern i.ruby (args ++ [pat]), helpers := i.helpers }

end Lydite
