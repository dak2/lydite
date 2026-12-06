import Fixture

open Lean (Name)
open Fixture

class Observe (α : Type) where
  shape : String
  json : α → String

open Observe

def jsonList (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"
def jsonStr (s : String) : String := "\"" ++ s ++ "\""

instance : Observe Nat := ⟨jsonStr "nat", toString⟩
instance : Observe Bool := ⟨jsonStr "bool", fun b => if b then "true" else "false"⟩

structure Val where
  shape : String
  json : String

def v {α : Type} [Observe α] (a : α) : Val := ⟨shape α, json a⟩

structure Case where
  fn : Name
  args : List Val
  result : Val

def Case.toJson (c : Case) : String :=
  let val (x : Val) := s!"\{\"shape\":{x.shape},\"value\":{x.json}}"
  s!"\{\"fn\":{jsonStr c.fn.toString},\"args\":{jsonList (c.args.map val)},\"result\":{val c.result}}"

def huge := 12345678901234567890123456789

def cases : List Case := [
  ⟨``add, [v 2, v 3], v (add 2 3)⟩,
  ⟨``add, [v huge, v huge], v (add huge huge)⟩,
  ⟨``arith, [v 100, v 7], v (arith 100 7)⟩,
  ⟨``arith, [v 3, v 0], v (arith 3 0)⟩,
  ⟨``subSat, [v 3, v 5], v (subSat 3 5)⟩,
  ⟨``subSat, [v huge, v 1], v (subSat huge 1)⟩,
  ⟨``divZero, [v 42], v (divZero 42)⟩,
  ⟨``pow, [v 3, v 200], v (pow 3 200)⟩,
  ⟨``bits, [v 0b101101, v 0b011011], v (bits 0b101101 0b011011)⟩,
  ⟨``bits, [v huge, v 99], v (bits huge 99)⟩,
  ⟨``gcdLog, [v 84, v 36], v (gcdLog 84 36)⟩,
  ⟨``gcdLog, [v 0, v 0], v (gcdLog 0 0)⟩,
  ⟨``lt, [v 2, v 3], v (lt 2 3)⟩,
  ⟨``lt, [v 3, v 3], v (lt 3 3)⟩,
  ⟨``eq, [v huge, v huge], v (eq huge huge)⟩,
  ⟨``sumSquares, [v 3, v huge], v (sumSquares 3 huge)⟩
]

def main : IO Unit := do
  let roots := (cases.map (·.fn)).eraseDups
  IO.println s!"\{\"roots\":{jsonList (roots.map (jsonStr ·.toString))},\"cases\":[\n{",\n".intercalate (cases.map Case.toJson)}\n]}"
