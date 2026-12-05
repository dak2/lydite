import Lean.Compiler.IR

open Lean IR

namespace Lydite

partial def calleesOf : FnBody → Array Name → Array Name
  | .vdecl _ _ e b, acc =>
    let acc := match e with
      | .fap c _ | .pap c _ => acc.push c
      | _ => acc
    calleesOf b acc
  | .jdecl _ _ v b, acc => calleesOf b (calleesOf v acc)
  | .case _ _ _ alts, acc => alts.foldl (fun acc alt => calleesOf alt.body acc) acc
  | b, acc => if b.isTerminal then acc else calleesOf b.body acc

def collect (env : Environment) (roots : Array Name) : Except String (Array Decl) := do
  let mut seen : NameSet := {}
  let mut out : Array Decl := #[]
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some d := findEnvDecl env n
        | throw s!"no IR for `{n}`: is it a computable def in a built module?"
      -- Not compiling the IR body: Lean sets the value at module init and leaves the body unreachable.
      if hasInitAttr env n then throw s!"`{n}` is set by `initialize`, which Lydite does not compile yet"
      out := out.push d
      if let .fdecl (body := b) .. := d then
        todo := (calleesOf b #[]).toList ++ todo
  return out

end Lydite
