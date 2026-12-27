import Programs

open Lean (Name)

structure Workload where
  fn : Name
  run : Nat → String
  sizes : List Nat
  bench : Nat

def workloads : List Workload := [
  ⟨``Programs.Text.csvSum, Programs.Text.csvSum, [0, 1, 40], 50000⟩,
  ⟨``Programs.Text.wordFreq, Programs.Text.wordFreq, [1, 30], 100000⟩,
  ⟨``Programs.Text.caesar, Programs.Text.caesar, [0, 25], 100000⟩,
  ⟨``Programs.Text.palindromes, Programs.Text.palindromes, [0, 12], 20000⟩,
  ⟨``Programs.Text.replaceWords, Programs.Text.replaceWords, [0, 20], 100000⟩,
  ⟨``Programs.Text.keyValues, Programs.Text.keyValues, [0, 12], 50000⟩,
  ⟨``Programs.Text.wrapText, Programs.Text.wrapText, [0, 40], 50000⟩,
  ⟨``Programs.Data.topPaid, Programs.Data.topPaid, [0, 3, 60], 50000⟩,
  ⟨``Programs.Data.byDept, Programs.Data.byDept, [0, 40], 50000⟩,
  ⟨``Programs.Data.dedup, Programs.Data.dedup, [0, 50], 3000⟩,
  ⟨``Programs.Data.setOps, Programs.Data.setOps, [0, 50], 50000⟩,
  ⟨``Programs.Data.sieve, Programs.Data.sieve, [0, 2, 100], 300000⟩,
  ⟨``Programs.Data.matrixMul, Programs.Data.matrixMul, [0, 1, 6], 60⟩,
  ⟨``Programs.Data.binSearch, Programs.Data.binSearch, [0, 30], 50000⟩,
  ⟨``Programs.Data.grid, Programs.Data.grid, [0, 30], 50000⟩,
  ⟨``Programs.Data.showEmp, Programs.Data.showEmp, [0, 7], 0⟩,
  ⟨``Programs.Data.showStaff, Programs.Data.showStaff, [0, 3, 60], 3000⟩,
  ⟨``Programs.Json.roundTrip, Programs.Json.roundTrip, [0, 5], 5000⟩,
  ⟨``Programs.Json.query, Programs.Json.query, [0, 5], 10000⟩,
  ⟨``Programs.Json.pretty, Programs.Json.pretty, [0, 3], 300⟩,
  ⟨``Programs.Interp.program, Programs.Interp.program, [0, 25], 5000⟩,
  ⟨``Programs.Interp.errors, Programs.Interp.errors, [0], 0⟩,
  ⟨``Programs.Numeric.collatz, Programs.Numeric.collatz, [1, 30], 30000⟩,
  ⟨``Programs.Numeric.fibBig, Programs.Numeric.fibBig, [0, 90], 20000⟩,
  ⟨``Programs.Numeric.gcdSum, Programs.Numeric.gcdSum, [0, 40], 100000⟩,
  ⟨``Programs.Numeric.fnv, Programs.Numeric.fnv, [0, 50], 300000⟩,
  ⟨``Programs.Numeric.bits, Programs.Numeric.bits, [0, 40], 100000⟩,
  ⟨``Programs.Numeric.stats, Programs.Numeric.stats, [1, 20], 100000⟩,
  ⟨``Programs.Packets.report, Programs.Packets.report, [0, 33, 1000], 20000⟩,
  ⟨``Programs.Meter.report, Programs.Meter.report, [8, 64, 200], 3000⟩,
  ⟨``Programs.Captions.index, Programs.Captions.index, [0, 3, 20], 300⟩,
  ⟨``Programs.Graphs.report, Programs.Graphs.report, [0, 1, 7, 50, 400], 1000⟩,
  ⟨``Programs.Codec.report, Programs.Codec.report, [0, 1, 7, 50, 400], 20000⟩,
  ⟨``Programs.Calendar.report, Programs.Calendar.report, [0, 1, 7, 50, 400], 3000⟩]

def jsonStr (s : String) : String :=
  "\"" ++ s.foldl (fun acc c =>
    acc ++ if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
      else if c.toNat < 32 then "\\u00" ++ String.ofList ((Nat.toDigits 16 (c.toNat + 256)).drop 1) else c.toString) "" ++ "\""

-- Not timed by `lake exe` from outside: process start and loading would swamp small workloads.
def timeNative (w : Workload) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => w.run w.bench
  let t1 ← IO.monoNanosNow
  if r.length == 0 then IO.eprintln s!"{w.fn}: empty result"
  return (t1 - t0) / 1000

def main (args : List String) : IO Unit := do
  let bench := args.contains "--bench"
  let mut rows := #[]
  for w in workloads do
    let results := w.sizes.map fun n => s!"[{n},{jsonStr (w.run n)}]"
    let native ← if bench && w.bench > 0 then do pure s!",\"native_us\":{← timeNative w}" else pure ""
    rows := rows.push s!"\{\"fn\":{jsonStr w.fn.toString},\"bench\":{w.bench}{native},\"results\":[{",".intercalate results}]}"
  IO.println s!"[\n{",\n".intercalate rows.toList}\n]"
