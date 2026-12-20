import Lean.Data.Json

open Lean (Json ToJson FromJson toJson fromJson?)

namespace Programs.Json

structure Item where
  id : Nat
  name : String
  tags : List String
  price : Float
  deriving ToJson, FromJson

private def items (n : Nat) : List Item :=
  (List.range n).map fun i => ⟨i, s!"item \"{i}\"", if i % 2 == 0 then ["even"] else ["odd", "x"], i.toFloat / 4⟩

def roundTrip (n : Nat) : String :=
  let text := (toJson (items n)).compress
  match Json.parse text >>= fromJson? (α := List Item) with
  | .ok xs => s!"{text.length} {xs.length} {(xs.map (·.id)).foldl (· + ·) 0}"
  | .error e => s!"error: {e}"

def query (n : Nat) : String :=
  let text := (toJson (items n)).compress
  match Json.parse text with
  | .ok (.arr xs) =>
    let names := xs.filterMap fun x => (x.getObjValAs? String "name").toOption
    let odd := xs.filter fun x => (x.getObjValAs? (List String) "tags").toOption |>.any (·.contains "odd")
    s!"{names.size} {odd.size} {names.back?}"
  | .ok _ => "not an array"
  | .error e => s!"error: {e}"

def pretty (n : Nat) : String :=
  let j := toJson (items n)
  let p := j.pretty
  s!"{p.length} {(p.splitOn "\n").length}"

end Programs.Json
