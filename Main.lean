import Lydite

open Lean

def usage := "usage: lydite compile <Module> [<decl>... | --with <Module>...] [-o DIR] [--proof-timeout SECONDS] [--strict] [--json] [--check | --verify]\n       lydite --version"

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
def initProjectSearchPath (mods : Array Name) : IO System.FilePath := do
  unless (← System.FilePath.pathExists "lakefile.toml") || (← System.FilePath.pathExists "lakefile.lean") do
    throw <| .userError "no lakefile.toml or lakefile.lean here: run lydite in the Lake project of <Module>"
  let sysroot ← lake #["env", "printenv", "LEAN_SYSROOT"]
  let lean := (sysroot : System.FilePath) / "bin" / "lean"
  let out ← IO.Process.output { cmd := lean.toString, args := #["--version"] }
  IO.ofExcept <| (Lydite.checkLeanVersion out.stdout).mapError IO.userError
  -- Not a bare `lake build`: it builds only default targets, leaving `mod` stale or unchecked.
  discard <| lake (#["build"] ++ mods.map toString)
  let path ← lake #["env", "printenv", "LEAN_PATH"]
  initSearchPath sysroot (System.SearchPath.parse path)
  return sysroot

def sourceJson (source : Option (Name × Position)) : List (String × Json) :=
  (source.map fun (m, p) => [("source", Json.mkObj
    [("module", toJson m.toString), ("line", toJson p.line), ("column", toJson p.column)])]).getD []

def Lydite.Unproved.json (u : Lydite.Unproved) : Json :=
  Json.mkObj <| [("decl", toJson u.decl.toString), ("axioms", toJson (u.axioms.map (·.toString)))] ++
    (if u.timedOut.isEmpty then [] else [("timed_out", toJson (u.timedOut.map (·.toString)))]) ++ sourceJson u.source

def Lydite.Skip.json (s : Lydite.Skip) : Json :=
  Json.mkObj <| [("decl", toJson s.decl.toString), ("kind", toJson s.kind.id), ("reason", toJson s.why)] ++
    sourceJson s.source ++
    (if s.suggestions.isEmpty then [] else [("suggestions", toJson (s.suggestions.map (·.toString)))])

def docJson (doc : Option String) : List (String × Json) := (doc.map fun d => [("doc", toJson d)]).getD []

-- Not the RBS file alone: an agent writing a caller gets each method's call shape without parsing it.
def Lydite.PubFn.json (f : Lydite.PubFn) (api : Lydite.Api) : Json :=
  let mod := api.mod
  let raises := match f.effect, f.error with
    | .io, _ => ["IOError"]
    | _, some _ => [s!"{Lydite.rubyPath mod}::Lydite::Error"]
    | _, none => []
  Json.mkObj <| [("decl", toJson f.decl.toString), ("method", toJson s!"{Lydite.rubyPath mod}.{f.name}"),
    ("params", Json.arr (f.params.map fun p => Json.mkObj
      [("name", toJson p.name), ("type", toJson p.ty.rbs), ("lean", toJson api.leanTexts[p.leanType]?),
        ("optional", toJson p.default.isSome)])),
    ("conditions", toJson (f.proofs.map (·.2.2.1) ++ f.bounds.map (·.2.1))),
    ("returns", toJson f.result.rbs), ("raises", toJson raises)] ++
    -- Not the RBS union of every method's error: a caller rescuing one method needs that method's `value` type.
    (match f.effect, f.error with
      | .io, _ | _, none => []
      | _, some e => [("error_value", toJson e.rbs)]) ++
    docJson f.doc

def Lydite.Api.newJson (a : Lydite.Api) (s : Lydite.PubStruct) : Json :=
  let types := match s.generic with
    | some (_, types) => types
    | none => s.flat.map fun f => (f.ty.rbs, f.leanType)
  let params := (s.generic.map fun (ps, _) => s!"[{", ".intercalate ps}]").getD ""
  Json.mkObj <| [("decl", toJson s.decl.toString), ("type", toJson (s.ruby ++ params)),
    ("new", toJson s!"{Lydite.rubyPath a.mod}::{s.ruby}.new"),
    ("fields", Json.arr ((s.flat.zip types).map fun (f, rbs, lean) => Json.mkObj <|
      [("name", toJson f.name), ("type", toJson rbs), ("lean", toJson a.leanTexts[lean]?),
        ("optional", toJson f.default.isSome)] ++ docJson f.doc)),
    ("conditions", toJson (a.conditionsOf s))] ++ docJson s.doc

-- Not the class names in `exports` alone: a caller also has to know how to build each argument.
def Lydite.Api.typesJson (a : Lydite.Api) : Array Json :=
  let classes := a.structs.filter (·.emitClass)
  let variants := a.variants.foldl (fun vs v => if vs.any (·.ruby == v.ruby) then vs else vs.push v) #[]
  (classes.filter (·.variant.isNone)).map a.newJson ++
    variants.map (fun v => Json.mkObj <|
      [("decl", toJson v.decl.toString), ("type", toJson (v.ruby ++ a.containerParams v.ruby)),
       ("constructors", Json.arr ((classes.filter (·.variant == some v.ruby)).map a.newJson))] ++ docJson v.doc) ++
    a.enums.map fun e => Json.mkObj <|
      [("decl", toJson e.decl.toString), ("type", toJson e.ty.rbs),
       ("symbols", toJson (match e.ty with | .enum _ syms => syms | _ => []))] ++ docJson e.doc

-- Not the warnings on stderr: a tool reads one JSON object on stdout instead of parsing English lines.
def report (out : IO.FS.Stream) (mod : String) (ok : Bool) (files : List System.FilePath)
    (api : Lydite.Api) (skipped : Array Lydite.Skip) (error : Option String := none) (stale : List System.FilePath := []) : IO Unit :=
  out.putStrLn <| Json.compress <| Json.mkObj <|
    [("ok", toJson ok), ("module", toJson mod), ("files", toJson (files.map (·.toString))),
     ("methods", toJson api.fns.size),
     ("exports", Json.arr (api.fns.map (·.json api))),
     ("types", Json.arr api.typesJson),
     ("skipped", Json.arr (skipped.map (·.json))),
     ("unproved", Json.arr (api.unproved.map (·.json))),
     ("unproved_theorems", (api.unprovedTheorems.map fun us => Json.arr (us.map (·.json))).getD .null)] ++
    (if stale.isEmpty then [] else [("stale", toJson (stale.map (·.toString)))]) ++
    (error.map fun e => [("error", Json.str e)]).getD []

-- Not a fixed name: a file or symlink already there would be written through; `.writeNew` refuses it.
-- Not the output's name plus a suffix: a long module name would pass the file system's limit.
def reserve (path : System.FilePath) (tag : String) : IO (System.FilePath × IO.FS.Handle) := do
  let pid ← IO.Process.getPID
  let mut last := ""
  for _ in [0:20] do
    let p := (path.parent.getD ".") / s!".lydite-{tag}-{pid}-{← IO.rand 0 999999}"
    try return (p, ← IO.FS.Handle.mk p .writeNew)
    catch e => last := toString e
  throw <| .userError s!"cannot create a file beside {path}: {last}"

-- Not crash-proof: two renames cannot replace a pair at once, but an error leaves the old pair in place.
-- Not keeping a replaced file's permissions: Lean's `Metadata` has no mode to copy.
-- Not `let mut` for what was done: a `catch` sees such variables as they were before its `try`.
def publish (files : List (System.FilePath × String)) : IO (Option String) := do
  let remove (ps : List System.FilePath) := ps.forM fun p => discard (IO.FS.removeFile p).toBaseIO
  let staged ← IO.mkRef ([] : List (System.FilePath × System.FilePath))
  for (path, text) in files do
    try
      if let some dir := path.parent then IO.FS.createDirAll dir
      if ← path.isDir then throw <| .userError "it is a directory"
      let (t, h) ← reserve path "new"
      staged.modify (· ++ [(path, t)])
      -- Not `IO.FS.writeFile`: it drops the error of its final flush, so a full disk passes as written.
      h.putStr text
      h.flush
    catch e =>
      remove ((← staged.get).map (·.2))
      return some s!"cannot write {path}: {e}"
  let saved ← IO.mkRef ([] : List (System.FilePath × System.FilePath))
  let placed ← IO.mkRef ([] : List System.FilePath)
  for (path, t) in ← staged.get do
    try
      -- Not `pathExists`: it follows a symlink, and a dangling one would be replaced without a backup.
      let there ← try discard path.symlinkMetadata; pure true catch | .noFileOrDirectory .. => pure false | e => throw e
      if there then
        let (b, _) ← reserve path "old"
        try IO.FS.rename path b catch e => discard (IO.FS.removeFile b).toBaseIO; throw e
        saved.modify (· ++ [(path, b)])
      IO.FS.rename t path
      placed.modify (· ++ [path])
    catch e =>
      remove (← placed.get)
      let mut lost := []
      for (p, b) in ← saved.get do
        if let .error _ ← (IO.FS.rename b p).toBaseIO then lost := lost ++ [s!"{p} is kept as {b}"]
      remove ((← staged.get).map (·.2))
      let note := if lost.isEmpty then "" else s!" (could not restore: {", ".intercalate lost})"
      return some s!"cannot write {path}: {e}{note}"
  remove ((← saved.get).map (·.2))
  return none

-- Not the `ir:` hash in the header: it misses hand edits, a changed signature or another Lydite version.
def outdated (files : List (System.FilePath × String)) : IO (List System.FilePath) := do
  let changed ← files.filterM fun (path, text) => do
    try return (← IO.FS.readBinFile path) != text.toUTF8 catch
      | .noFileOrDirectory .. => return true
      -- Not `e` alone: reading a directory gives an error without its path.
      | e => throw <| .userError s!"cannot read {path}: {e}"
  return changed.map (·.1)

-- Not stdout for the report: under `--json` it goes to a file that the parent `lydite` prints.
-- Not one file per module: a type two modules share (`Common.Money`) must be one Ruby class to pass between
-- them, so `with` modules join `mod`'s file and namespace (`Shipping.quote` → `Billing.shipping_quote`).
unsafe def compile (mod : Name) (roots : Array Name) (outDir : System.FilePath) (strict := false)
    (json : Option IO.FS.Stream := none) (check := false) (verify := false)
    (with_ : Array Name := #[]) (proofTimeout : Option Nat := none) : IO UInt32 := do
  let mods := with_.foldl (fun ms m => if ms.contains m then ms else ms.push m) #[mod]
  let fatal (msg : String) (written : List System.FilePath := []) (api := default) (skipped := #[]) : IO UInt32 := do
    if let some out := json then report out mod.toString false written api skipped msg else IO.eprintln s!"lydite: {msg}"
    return 1
  let sysroot ← try initProjectSearchPath mods catch e => return ← fatal (toString e)
  enableInitializersExecution
  let env ← try importModules (mods.map ({ module := · })) {} (loadExts := true)
    catch e => return ← fatal s!"cannot load `{", ".intercalate (mods.map toString).toList}`: {e}"
  let rel := "/".intercalate (mod.components.map (·.toString.decapitalize))
  let file := outDir / (rel ++ ".rb")
  let options := (proofTimeout.map (Lydite.lydite.proofTimeout.set {} ·)).getD {}
  let ctx : Core.Context := { fileName := "", fileMap := default, options }
  -- Not failing on what cannot be compiled: with no names given, such a definition is left out.
  let whole := roots.isEmpty
  let mut roots := roots
  let mut left : Array Lydite.Skip := #[]
  let mut theorems : Option (Array Lydite.Unproved) := none
  if whole then
    let found ← mods.foldlM (init := #[]) fun acc m => do
      return acc ++ (← (Lydite.moduleRoots m).run'.toIO' ctx { env }).filter (!acc.contains ·)
    theorems := some (← mods.flatMapM fun m => do (Lydite.unprovedTheorems m).run'.toIO' ctx { env })
    roots := #[]
    for r in found do
      if (IR.findEnvDecl env r).isSome then roots := roots.push r
      else
        let why := if isNoncomputable env r then "it is noncomputable"
          else if let some impl := Compiler.getImplementedBy? env r then s!"its code is `{impl}` (implemented_by)"
          else "it has no compiled code"
        left := left.push { decl := r, kind := .noCode, why }
  -- Not "no IR" later: a misspelled or code-less name is the caller's to fix, so say which and why.
  let unusable := roots.filterMap fun r =>
    if !env.contains r then
      let near := Lydite.suggest env r
      let hint := if near.isEmpty then "" else s!"; did you mean {", ".intercalate (near.map (s!"`{·}`")).toList}?"
      some { decl := r, kind := .unknownName, why := s!"no definition `{r}`{hint}", suggestions := near : Lydite.Skip }
    else if (IR.findEnvDecl env r).isNone then
      let why := if isNoncomputable env r then "it is noncomputable"
        else if let some impl := Compiler.getImplementedBy? env r then s!"its code is `{impl}` (implemented_by)"
        else "it has no compiled code"
      some { decl := r, kind := .noCode, why := s!"`{r}` cannot be compiled: {why}" }
    else none
  if !unusable.isEmpty then
    let some out := json | do
      for s in unusable do IO.eprintln s!"lydite: {s.why}"
      return 1
    let located ← try (unusable.mapM Lydite.Skip.locate).toIO' ctx { env } catch _ => pure unusable
    report out mod.toString false [] default located s!"{unusable.size} of the named definitions cannot be compiled"
    return 1
  let refs ← (Lydite.specRefs roots).toIO' ctx { env }
  let accept env names := discard <| Lydite.collect env names refs >>= (Lydite.checkExterns ·.1)
  -- Not `normalize`: it keeps symlinks, and a string prefix also matches a sibling like `lib/lean-extra`.
  let canonical (p : System.FilePath) : IO (List String) := do
    return (← try IO.FS.realPath p catch _ => pure p.normalize).components
  let lib ← canonical (← getLibDir sysroot)
  let library ← env.header.moduleNames.foldlM (init := {}) fun set m => do
    let olean ← try findOLean m catch _ => return set
    return if lib.isPrefixOf (← canonical olean) then set.insert m else set
  let (api, env) ← try (Lydite.publicApi mod roots library whole json.isSome accept).toIO' ctx { env }
    catch e => return ← fatal (toString e)
  if whole then roots := api.fns.map (·.decl)
  let result := do
    let (decls, specs) ← Lydite.collect env (roots ++ api.roots) refs
    let src ← Lydite.emitModule mod roots decls api (Lean.getInitFnNameFor? env) specs
      -- Not `env.contains` alone: an `implemented_by` target such as `Lean.Name.str._override` is generated too.
      fun n => env.contains n && Compiler.getImplementedBy? env n.getPrefix != some n
    return (src, Lydite.emitRbs api)
  let found := left ++ api.skipped
  let missing ← try (found.mapM Lydite.Skip.locate).toIO' ctx { env } catch _ => pure found
  let locate (us : Array Lydite.Unproved) : IO (Array Lydite.Unproved) := do
    try (us.mapM Lydite.Unproved.locate).toIO' ctx { env } catch _ => pure us
  let api := { api with unproved := ← locate api.unproved, unprovedTheorems := ← theorems.mapM locate }
  let unprovedThms := api.unprovedTheorems.getD #[]
  match result with
  | .error e => fatal e [] api missing
  | .ok (src, rbs) =>
    let lines := missing.map (fun s => s!"`{s.decl}` gets no public method: {s.why}") ++
      api.unproved.map (fun u => s!"`{u.decl}` {u.why mod}") ++
      unprovedThms.map fun u => s!"theorem `{u.decl}` {u.why mod}"
    -- Not writing a partial module: under `--strict` a caller relies on every definition being there.
    if strict && !lines.isEmpty then
      if let some out := json then
        let error := "; ".intercalate <|
          (if missing.isEmpty then [] else [s!"{missing.size} definitions get no public method (--strict)"]) ++
          (if api.unproved.isEmpty then [] else [s!"{api.unproved.size} definitions depend on `sorry` or an axiom (--strict)"]) ++
          (if unprovedThms.isEmpty then [] else [s!"{unprovedThms.size} theorems depend on `sorry` or an axiom (--strict)"])
        report out mod.toString false [] api missing error
      else
        for l in lines do IO.eprintln s!"lydite: error: {l}"
      return 1
    let warn := lines.forM fun l => IO.eprintln s!"lydite: warning: {l}"
    -- Not writing under `--check`: the run only says whether the module compiles and what it exports.
    if check then
      if let some out := json then report out mod.toString true [] api missing; return 0
      IO.println s!"{mod} compiles: {api.fns.size} public methods"
      warn
      return 0
    let sig := file.withExtension "rbs"
    if verify then
      let stale ← try outdated [(file, src), (sig, rbs)] catch e => return ← fatal (toString e) [] api missing
      let error := if stale.isEmpty then none
        else some s!"out of date: {", ".intercalate (stale.map toString)}; compile again without --verify"
      if let some out := json then report out mod.toString stale.isEmpty [] api missing error stale
      else if let some e := error then IO.eprintln s!"lydite: {e}"
      else IO.println s!"{file} and {sig} are up to date"
      if json.isNone then warn
      return if stale.isEmpty then 0 else 1
    -- Not writing in place: a failure on the second file would leave new Ruby beside stale signatures.
    if let some e ← publish [(file, src), (sig, rbs)] then return ← fatal e [] api missing
    if let some out := json then report out mod.toString true [file, sig] api missing; return 0
    IO.println s!"wrote {file} and {sig}"
    if whole then IO.println s!"{api.fns.size} public methods"
    warn
    return 0

unsafe def compileCmd (argv : List String) (reportTo : Option String) : IO UInt32 := do
  let strict := argv.contains "--strict"
  let json := argv.contains "--json"
  let check := argv.contains "--check"
  let verify := argv.contains "--verify"
  let flags := ["--strict", "--json", "--check", "--verify"]
  -- Not dropping the flags first: `--with --strict Shipping` would take `Shipping` as its module,
  -- and `-o --stict` would write into a directory named after the typo.
  let rec parse : List String → Option (List String × Option String × Option Nat × List String)
    | "--with" :: m :: rest => if m.startsWith "-" then none else (parse rest).map fun (ws, o, t, as) => (m :: ws, o, t, as)
    | "-o" :: d :: rest => if d.startsWith "-" then none else (parse rest).bind fun (ws, o, t, as) =>
        if o.isSome then none else some (ws, some d, t, as)
    | "--proof-timeout" :: s :: rest => do
      let (ws, o, t, as) ← parse rest
      if t.isSome then none else return (ws, o, some (← s.toNat?), as)
    | ["--with"] | ["-o"] | ["--proof-timeout"] => none
    | a :: rest => if flags.contains a then parse rest
      -- Not reading an unknown flag as a definition name: `--stict` would fail with a confusing "no IR".
      else if a.startsWith "-" then none
      else (parse rest).map fun (ws, o, t, as) => (ws, o, t, a :: as)
    | [] => some ([], none, none, [])
  let bad (mod : String) : IO UInt32 := do
    if json then report (← IO.getStdout) mod false [] default #[] usage else IO.eprintln usage
    return 2
  -- Not the first non-flag word: it may be the value of `-o` or `--with`.
  let rec positional : List String → String
    | "--with" :: v :: rest | "-o" :: v :: rest | "--proof-timeout" :: v :: rest => positional (if v.startsWith "-" then v :: rest else rest)
    | a :: rest => if a.startsWith "-" then positional rest else a
    | [] => ""
  let some (with_, outDir, proofTimeout, mod :: roots) := parse argv | bad (positional argv)
  let outDir : System.FilePath := outDir.getD "lydite_out"
  -- Not names with `--with`: which module each name's method would come from is left for later.
  if !with_.isEmpty && !roots.isEmpty then return ← bad mod
  -- Not letting one win: `--check` ignores the files that `--verify` is about.
  if check && verify then return ← bad mod
  let run json := compile mod.toName (roots.toArray.map String.toName) outDir strict json check verify
    (with_.toArray.map String.toName) proofTimeout
  unless json do return ← run none
  if let some path := reportTo then
    return ← run (some (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .write)))
  -- Not this process: an `initialize` of an imported module, or a process it spawns, may write to
  -- stdout, which would break the JSON; a child `lydite` with stdout discarded writes the report to a file.
  -- Not piped to stderr: a background process could hold the pipe open, and its bytes need not be UTF-8.
  let out ← IO.getStdout
  let viaChild : IO UInt32 := do
    let (_, path) ← IO.FS.createTempFile
    try
      let cmd := (← IO.appPath).toString
      let child ← IO.Process.spawn { cmd, args := (["--report-to", path.toString, "compile"] ++ argv).toArray, stdout := .null }
      let code ← child.wait
      let text ← IO.FS.readFile path
      -- Not any text: a child stopped mid-write leaves a truncated object.
      if (Json.parse text).isOk then IO.print text; return code
      report out mod false [] default #[] s!"lydite exited with {code} before reporting"
      return if code == 0 then 1 else code
    finally
      discard (IO.FS.removeFile path).toBaseIO
  try viaChild catch e =>
    report out mod false [] default #[] s!"cannot run the compiler: {e}"
    return 1

-- Not returning the code: Lean would first wait for the thread of a proof that ran out of time.
unsafe def compileAndExit (argv : List String) (reportTo : Option String) : IO UInt32 := do
  IO.Process.exit (← compileCmd argv reportTo).toUInt8

unsafe def main : List String → IO UInt32
  | "compile" :: argv => compileAndExit argv none
  -- Not an environment variable: a nested `lydite` started by an `initialize` would inherit it.
  | "--report-to" :: path :: "compile" :: argv => compileAndExit argv (some path)
  | ["--version"] => do
    -- Not the version alone: a project on another Lean cannot be compiled, so say which one this is.
    IO.println s!"lydite {Lydite.version} (Lean {Lean.versionString})"
    return 0
  | ["--help"] => do IO.println usage; return 0
  | _ => do IO.eprintln usage; return 2
