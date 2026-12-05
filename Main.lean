import Lydite

open Lean

def usage := "usage: lydite-gen <Lean.Module> <RubyModule> <decl>... [-o out.rb]"

def main (args : List String) : IO UInt32 := do
  let (out?, args) := match args.reverse with
    | path :: "-o" :: rest => (some path, rest.reverse)
    | _ => (none, args)
  let mod :: rubyModule :: roots@(_ :: _) := args
    | IO.eprintln usage; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  let roots := roots.toArray.map String.toName
  match Lydite.collect env roots >>= Lydite.emitModule mod.toName rubyModule roots with
  | .error e => IO.eprintln s!"lydite-gen: {e}"; return 1
  | .ok src =>
    match out? with
    | some path => IO.FS.writeFile path src
    | none => IO.print src
    return 0
