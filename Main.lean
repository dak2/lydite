import Lydite

open Lean

def usage := "usage: lydite compile <Module> <decl>... [-o DIR]"

def compile (mod : Name) (roots : Array Name) (outDir : System.FilePath) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {}
  let rel := "/".intercalate (mod.components.map (·.toString.decapitalize))
  let file := outDir / (rel ++ ".rb")
  let result := do
    let pub ← Lydite.publicFns env mod roots
    let src ← Lydite.collect env roots >>= (Lydite.emitModule mod roots · pub)
    return (src, Lydite.emitRbs mod pub)
  match result with
  | .error e => IO.eprintln s!"lydite: {e}"; return 1
  | .ok (src, rbs) =>
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file src
    IO.FS.writeFile (file.withExtension "rbs") rbs
    IO.println s!"wrote {file} and {file.withExtension "rbs"}"
    return 0

def main : List String → IO UInt32
  | "compile" :: args => do
    let (outDir, args) := match args.reverse with
      | dir :: "-o" :: rest => ((dir : System.FilePath), rest.reverse)
      | _ => ("lydite_out", args)
    let mod :: roots@(_ :: _) := args | IO.eprintln usage; return 2
    compile mod.toName (roots.toArray.map String.toName) outDir
  | _ => do IO.eprintln usage; return 2
