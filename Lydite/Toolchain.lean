import Lean

namespace Lydite

def leanVersionOf (out : String) : Option String :=
  match out.splitOn "version " with
  | [_, rest] => some (rest.takeWhile (fun c => c != ',' && c != ' ' && c != ')')).toString
  | _ => none

-- Not reading .olean files of another Lean version: their format changes between releases.
def checkLeanVersion (leanVersionOutput : String) : Except String Unit := do
  let some v := leanVersionOf leanVersionOutput
    | throw s!"cannot read the project's Lean version from `{leanVersionOutput.trimAscii}`"
  unless v == Lean.versionString do
    throw s!"this project uses Lean {v}; Lydite was built with Lean {Lean.versionString}"

end Lydite
