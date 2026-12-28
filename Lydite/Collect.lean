import Lean.Compiler.IR
import Lean.Compiler.ExportAttr
import Lydite.Prelude
import Lydite.Walk

open Lean IR

namespace Lydite

def externName (f : Name) (ext : ExternAttrData) : String :=
  match getExternEntryFor ext `c with
  | some (.standard _ n) => n
  | _ => "lydite_" ++ f.mangle ""

-- Not every module's entries on each lookup: a compile asks for many externs.
def exportTable (env : Environment) : Std.HashMap String Name := Id.run do
  let mut m := {}
  for i in [0:env.header.moduleNames.size] do
    for (decl, c) in exportAttr.ext.getModuleEntries env i do
      m := m.insert c.toString decl
  return m

-- Not an unsupported extern when Lean itself defines it: an `@[export]` function with the same C name is its code.
def viaExport (env : Environment) (exports : Std.HashMap String Name) : Decl → Option Decl
  | .extern f xs ty ext => do
    let n := externName f ext
    if (Prelude.find? n).isSome then none
    let g ← exports.get? n
    let .fdecl (xs := ys) .. ← findEnvDecl env g | none
    -- Not a call across differing borrow flags: the caller would skip an `inc` the callee's `dec` relies on.
    guard (xs.size == ys.size && (xs.zip ys).all fun (p, q) => p.borrow == q.borrow)
    let r : VarId := ⟨xs.foldl (fun m p => max m (p.x.idx + 1)) 0⟩
    return .fdecl f xs ty (.vdecl r ty (mkFap g (xs.map (.var ·.x))) (.ret (.var r))) { maxJp := 0, maxVar := r.idx }
  | _ => none

def collect (env : Environment) (roots : Array Name) (refs : SpecRefs) :
    Except String (Array Decl × NameMap SpecCall) := do
  let mut seen : NameSet := {}
  let mut out : Array Decl := #[]
  let mut specs : NameMap SpecCall := {}
  let mut todo := roots.toList
  let mut walks : Walk.Callees := {}
  let exports := exportTable env
  -- Not a function whose Ruby is not made from its IR.
  let isCode := fun f => (Prelude.findIntrinsic? f).isNone && (specCall env refs f).isNone && (getInitFnNameFor? env f).isNone
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some d := walks[n]? <|> findEnvDecl env n
        | throw s!"no IR for `{n}`: is it a computable def in a built module?"
      let (d, found) := walkChars env isCode ((viaExport env exports d).getD d)
      walks := found.fold (·.insert) walks
      out := out.push d
      if let some c := specCall env refs n then
        specs := specs.insert n c
        if c.guard.isNone then continue
      -- Not the callees of an intrinsic without a guard: its Ruby code never runs Lean's.
      if (Prelude.findIntrinsic? n).any (·.guard.isNone) then continue
      -- Not following the IR body: Lean sets the value from the init function and leaves the body unreachable.
      if let some i := getInitFnNameFor? env n then
        todo := i :: ``IO.Error.toString :: todo
      else if let .fdecl (body := b) .. := d then
        todo := (calls b #[]).toList.filter (Walk.ruby? · |>.isNone) ++ todo
  return (out, specs)

end Lydite
