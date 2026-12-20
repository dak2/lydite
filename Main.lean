import Lydite

open Lean

def usage := "usage: lydite compile <Module> [<decl>...] [-o DIR] [--strict]\n       lydite --version"

def lake (args : Array String) : IO String := do
  let cmd := s!"lake {" ".intercalate args.toList}"
  let out ← try IO.Process.output { cmd := "lake", args }
    catch _ => throw <| .userError "`lake` not found: install Lean with elan"
  if out.exitCode != 0 then
    if out.stderr.startsWith "could not execute external process" then
      throw <| .userError "`lake` not found: install Lean with elan"
    throw <| .userError s!"`{cmd}` failed:\n{out.stdout}{out.stderr}"
  return out.stdout.trimAsciiEnd.toString

-- Not findSysroot: it needs `lean` on PATH; lake reports the sysroot and search path it builds with.
def initProjectSearchPath (mod : Name) : IO Unit := do
  unless (← System.FilePath.pathExists "lakefile.toml") || (← System.FilePath.pathExists "lakefile.lean") do
    throw <| .userError "no lakefile.toml or lakefile.lean here: run lydite in the Lake project of <Module>"
  let sysroot ← lake #["env", "printenv", "LEAN_SYSROOT"]
  let lean := (sysroot : System.FilePath) / "bin" / "lean"
  let out ← IO.Process.output { cmd := lean.toString, args := #["--version"] }
  IO.ofExcept <| (Lydite.checkLeanVersion out.stdout).mapError IO.userError
  -- Not a bare `lake build`: it builds only default targets, leaving `mod` stale or unchecked.
  discard <| lake #["build", mod.toString]
  let path ← lake #["env", "printenv", "LEAN_PATH"]
  initSearchPath sysroot (System.SearchPath.parse path)

unsafe def compile (mod : Name) (roots : Array Name) (outDir : System.FilePath) (strict := false) :
    IO UInt32 := do
  try initProjectSearchPath mod catch e => IO.eprintln s!"lydite: {e}"; return 1
  enableInitializersExecution
  let env ← try importModules #[{ module := mod }] {} (loadExts := true)
    catch e => IO.eprintln s!"lydite: cannot load `{mod}`: {e}"; return 1
  let rel := "/".intercalate (mod.components.map (·.toString.decapitalize))
  let file := outDir / (rel ++ ".rb")
  let ctx : Core.Context := { fileName := "", fileMap := default }
  -- Not failing on what cannot be compiled: with no names given, such a definition is left out.
  let whole := roots.isEmpty
  let mut roots := roots
  let mut left : Array (Name × String) := #[]
  if whole then
    let found ← (Lydite.moduleRoots mod).run'.toIO' ctx { env }
    roots := #[]
    for r in found do
      if (IR.findEnvDecl env r).isSome then roots := roots.push r
      else
        let why := if isNoncomputable env r then "it is noncomputable"
          else if let some impl := Compiler.getImplementedBy? env r then s!"its code is `{impl}` (implemented_by)"
          else "it has no compiled code"
        left := left.push (r, why)
  let keys ← Lydite.specKeys env
  let accept env names := discard <| Lydite.collect env names keys >>= (Lydite.checkExterns ·.1)
  let (api, env) ← try (Lydite.publicApi mod roots whole accept).toIO' ctx { env }
    catch e => IO.eprintln s!"lydite: {e}"; return 1
  if whole then roots := api.fns.map (·.decl)
  let result := do
    let (decls, specs) ← Lydite.collect env (roots ++ api.roots) keys
    let src ← Lydite.emitModule mod roots decls api (Lean.getInitFnNameFor? env) specs
      -- Not `env.contains` alone: an `implemented_by` target such as `Lean.Name.str._override` is generated too.
      fun n => env.contains n && Compiler.getImplementedBy? env n.getPrefix != some n
    return (src, Lydite.emitRbs api)
  match result with
  | .error e => IO.eprintln s!"lydite: {e}"; return 1
  | .ok (src, rbs) =>
    let missing := left ++ api.skipped
    -- Not writing a partial module: under `--strict` a caller relies on every definition being there.
    if strict && !missing.isEmpty then
      for (r, why) in missing do
        IO.eprintln s!"lydite: error: `{r}` gets no public method: {why}"
      return 1
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file src
    IO.FS.writeFile (file.withExtension "rbs") rbs
    IO.println s!"wrote {file} and {file.withExtension "rbs"}"
    if whole then IO.println s!"{api.fns.size} public methods"
    for (r, why) in missing do
      IO.eprintln s!"lydite: warning: `{r}` gets no public method: {why}"
    return 0

unsafe def main : List String → IO UInt32
  | "compile" :: args => do
    let strict := args.contains "--strict"
    let args := args.filter (· != "--strict")
    let (outDir, args) := match args.reverse with
      | dir :: "-o" :: rest => ((dir : System.FilePath), rest.reverse)
      | _ => ("lydite_out", args)
    let mod :: roots := args | IO.eprintln usage; return 2
    -- Not reading an unknown flag as a definition name: `--stict` would fail with a confusing "no IR".
    if (mod :: roots).any (·.startsWith "-") then IO.eprintln usage; return 2
    compile mod.toName (roots.toArray.map String.toName) outDir strict
  | ["--version"] => do
    -- Not the version alone: a project on another Lean cannot be compiled, so say which one this is.
    IO.println s!"lydite {Lydite.version} (Lean {Lean.versionString})"
    return 0
  | ["--help"] => do IO.println usage; return 0
  | _ => do IO.eprintln usage; return 2
