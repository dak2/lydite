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
instance : Observe Int := ⟨jsonStr "int", toString⟩
instance : Observe Bool := ⟨jsonStr "bool", fun b => if b then "true" else "false"⟩

-- Not covering scalar constructor fields (Bool, UInt*): the Ruby decoder reads object fields only.
def indShape (ctors : List (String × List String)) (name := "") : String :=
  s!"\{\"name\":{jsonStr name},\"ind\":{jsonList (ctors.map fun (n, fs) => jsonList [jsonStr n, jsonList fs])}}"
def ctorJson (name : String) (fields : List String := []) : String :=
  s!"\{\"ctor\":{jsonStr name},\"fields\":{jsonList fields}}"

instance {α : Type} [Observe α] : Observe (List α) where
  shape := s!"\{\"list\":{shape α}}"
  json xs := jsonList (xs.map json)

instance {α : Type} [Observe α] : Observe (Option α) where
  shape := indShape [("none", []), ("some", [shape α])]
  json | none => ctorJson "none" | some a => ctorJson "some" [json a]

instance {α β : Type} [Observe α] [Observe β] : Observe (α × β) where
  shape := indShape [("mk", [shape α, shape β])]
  json p := ctorJson "mk" [json p.1, json p.2]

instance : Observe Color where
  shape := indShape [("red", []), ("green", []), ("blue", [])]
  json | .red => ctorJson "red" | .green => ctorJson "green" | .blue => ctorJson "blue"

instance : Observe Point where
  shape := indShape [("mk", [shape Nat, shape Nat])]
  json p := ctorJson "mk" [json p.x, json p.y]

instance : Observe Shape where
  shape := indShape [("circle", [shape Nat]), ("rect", [shape Nat, shape Nat]), ("dot", [])]
  json
    | .circle r => ctorJson "circle" [json r]
    | .rect w h => ctorJson "rect" [json w, json h]
    | .dot => ctorJson "dot"

partial def treeJson : Tree → String
  | .leaf => ctorJson "leaf"
  | .node l v r => ctorJson "node" [treeJson l, json v, treeJson r]

instance : Observe Tree where
  shape := indShape [("leaf", []), ("node", [jsonStr "Tree", shape Nat, jsonStr "Tree"])] "Tree"
  json := treeJson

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

def hugeInt : Int := 12345678901234567890123456789

def cases : List Case := [
  ⟨``IntOps.arith, [v (7 : Int), v (2 : Int)], v (IntOps.arith (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.arith, [v (-7 : Int), v (2 : Int)], v (IntOps.arith (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.arith, [v (7 : Int), v (-2 : Int)], v (IntOps.arith (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.arith, [v (-7 : Int), v (-2 : Int)], v (IntOps.arith (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.arith, [v (7 : Int), v (0 : Int)], v (IntOps.arith (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.arith, [v (-7 : Int), v (0 : Int)], v (IntOps.arith (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.arith, [v (0 : Int), v (3 : Int)], v (IntOps.arith (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.arith, [v (6 : Int), v (3 : Int)], v (IntOps.arith (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.arith, [v (-6 : Int), v (3 : Int)], v (IntOps.arith (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.arith, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.arith (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.arith, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.arith (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.ediv, [v (7 : Int), v (2 : Int)], v (IntOps.ediv (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.ediv, [v (-7 : Int), v (2 : Int)], v (IntOps.ediv (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.ediv, [v (7 : Int), v (-2 : Int)], v (IntOps.ediv (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.ediv, [v (-7 : Int), v (-2 : Int)], v (IntOps.ediv (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.ediv, [v (7 : Int), v (0 : Int)], v (IntOps.ediv (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.ediv, [v (-7 : Int), v (0 : Int)], v (IntOps.ediv (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.ediv, [v (0 : Int), v (3 : Int)], v (IntOps.ediv (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.ediv, [v (6 : Int), v (3 : Int)], v (IntOps.ediv (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.ediv, [v (-6 : Int), v (3 : Int)], v (IntOps.ediv (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.ediv, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.ediv (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.ediv, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.ediv (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.emod, [v (7 : Int), v (2 : Int)], v (IntOps.emod (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.emod, [v (-7 : Int), v (2 : Int)], v (IntOps.emod (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.emod, [v (7 : Int), v (-2 : Int)], v (IntOps.emod (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.emod, [v (-7 : Int), v (-2 : Int)], v (IntOps.emod (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.emod, [v (7 : Int), v (0 : Int)], v (IntOps.emod (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.emod, [v (-7 : Int), v (0 : Int)], v (IntOps.emod (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.emod, [v (0 : Int), v (3 : Int)], v (IntOps.emod (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.emod, [v (6 : Int), v (3 : Int)], v (IntOps.emod (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.emod, [v (-6 : Int), v (3 : Int)], v (IntOps.emod (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.emod, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.emod (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.emod, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.emod (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.tdiv, [v (7 : Int), v (2 : Int)], v (IntOps.tdiv (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-7 : Int), v (2 : Int)], v (IntOps.tdiv (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (7 : Int), v (-2 : Int)], v (IntOps.tdiv (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-7 : Int), v (-2 : Int)], v (IntOps.tdiv (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (7 : Int), v (0 : Int)], v (IntOps.tdiv (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-7 : Int), v (0 : Int)], v (IntOps.tdiv (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tdiv, [v (0 : Int), v (3 : Int)], v (IntOps.tdiv (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.tdiv, [v (6 : Int), v (3 : Int)], v (IntOps.tdiv (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-6 : Int), v (3 : Int)], v (IntOps.tdiv (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tdiv, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.tdiv (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.tdiv (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.tmod, [v (7 : Int), v (2 : Int)], v (IntOps.tmod (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tmod, [v (-7 : Int), v (2 : Int)], v (IntOps.tmod (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tmod, [v (7 : Int), v (-2 : Int)], v (IntOps.tmod (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tmod, [v (-7 : Int), v (-2 : Int)], v (IntOps.tmod (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tmod, [v (7 : Int), v (0 : Int)], v (IntOps.tmod (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tmod, [v (-7 : Int), v (0 : Int)], v (IntOps.tmod (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tmod, [v (0 : Int), v (3 : Int)], v (IntOps.tmod (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.tmod, [v (6 : Int), v (3 : Int)], v (IntOps.tmod (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tmod, [v (-6 : Int), v (3 : Int)], v (IntOps.tmod (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tmod, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.tmod (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.tmod, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.tmod (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.fdiv, [v (7 : Int), v (2 : Int)], v (IntOps.fdiv (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-7 : Int), v (2 : Int)], v (IntOps.fdiv (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (7 : Int), v (-2 : Int)], v (IntOps.fdiv (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-7 : Int), v (-2 : Int)], v (IntOps.fdiv (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (7 : Int), v (0 : Int)], v (IntOps.fdiv (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-7 : Int), v (0 : Int)], v (IntOps.fdiv (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fdiv, [v (0 : Int), v (3 : Int)], v (IntOps.fdiv (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.fdiv, [v (6 : Int), v (3 : Int)], v (IntOps.fdiv (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-6 : Int), v (3 : Int)], v (IntOps.fdiv (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fdiv, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.fdiv (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.fdiv (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.fmod, [v (7 : Int), v (2 : Int)], v (IntOps.fmod (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fmod, [v (-7 : Int), v (2 : Int)], v (IntOps.fmod (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fmod, [v (7 : Int), v (-2 : Int)], v (IntOps.fmod (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fmod, [v (-7 : Int), v (-2 : Int)], v (IntOps.fmod (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fmod, [v (7 : Int), v (0 : Int)], v (IntOps.fmod (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fmod, [v (-7 : Int), v (0 : Int)], v (IntOps.fmod (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fmod, [v (0 : Int), v (3 : Int)], v (IntOps.fmod (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.fmod, [v (6 : Int), v (3 : Int)], v (IntOps.fmod (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fmod, [v (-6 : Int), v (3 : Int)], v (IntOps.fmod (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fmod, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.fmod (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.fmod, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.fmod (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.lt, [v (7 : Int), v (2 : Int)], v (IntOps.lt (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.lt, [v (-7 : Int), v (2 : Int)], v (IntOps.lt (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.lt, [v (7 : Int), v (-2 : Int)], v (IntOps.lt (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.lt, [v (-7 : Int), v (-2 : Int)], v (IntOps.lt (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.lt, [v (7 : Int), v (0 : Int)], v (IntOps.lt (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.lt, [v (-7 : Int), v (0 : Int)], v (IntOps.lt (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.lt, [v (0 : Int), v (3 : Int)], v (IntOps.lt (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.lt, [v (6 : Int), v (3 : Int)], v (IntOps.lt (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.lt, [v (-6 : Int), v (3 : Int)], v (IntOps.lt (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.lt, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.lt (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.lt, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.lt (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.le, [v (7 : Int), v (2 : Int)], v (IntOps.le (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.le, [v (-7 : Int), v (2 : Int)], v (IntOps.le (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.le, [v (7 : Int), v (-2 : Int)], v (IntOps.le (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.le, [v (-7 : Int), v (-2 : Int)], v (IntOps.le (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.le, [v (7 : Int), v (0 : Int)], v (IntOps.le (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.le, [v (-7 : Int), v (0 : Int)], v (IntOps.le (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.le, [v (0 : Int), v (3 : Int)], v (IntOps.le (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.le, [v (6 : Int), v (3 : Int)], v (IntOps.le (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.le, [v (-6 : Int), v (3 : Int)], v (IntOps.le (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.le, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.le (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.le, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.le (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.eq, [v (7 : Int), v (2 : Int)], v (IntOps.eq (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.eq, [v (-7 : Int), v (2 : Int)], v (IntOps.eq (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.eq, [v (7 : Int), v (-2 : Int)], v (IntOps.eq (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.eq, [v (-7 : Int), v (-2 : Int)], v (IntOps.eq (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.eq, [v (7 : Int), v (0 : Int)], v (IntOps.eq (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.eq, [v (-7 : Int), v (0 : Int)], v (IntOps.eq (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.eq, [v (0 : Int), v (3 : Int)], v (IntOps.eq (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.eq, [v (6 : Int), v (3 : Int)], v (IntOps.eq (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.eq, [v (-6 : Int), v (3 : Int)], v (IntOps.eq (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.eq, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.eq (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.eq, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.eq (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.abs, [v (0 : Int)], v (IntOps.abs (0 : Int))⟩,
  ⟨``IntOps.abs, [v (5 : Int)], v (IntOps.abs (5 : Int))⟩,
  ⟨``IntOps.abs, [v (-5 : Int)], v (IntOps.abs (-5 : Int))⟩,
  ⟨``IntOps.abs, [v (hugeInt : Int)], v (IntOps.abs (hugeInt : Int))⟩,
  ⟨``IntOps.abs, [v (-hugeInt : Int)], v (IntOps.abs (-hugeInt : Int))⟩,
  ⟨``IntOps.toNat, [v (0 : Int)], v (IntOps.toNat (0 : Int))⟩,
  ⟨``IntOps.toNat, [v (5 : Int)], v (IntOps.toNat (5 : Int))⟩,
  ⟨``IntOps.toNat, [v (-5 : Int)], v (IntOps.toNat (-5 : Int))⟩,
  ⟨``IntOps.toNat, [v (hugeInt : Int)], v (IntOps.toNat (hugeInt : Int))⟩,
  ⟨``IntOps.toNat, [v (-hugeInt : Int)], v (IntOps.toNat (-hugeInt : Int))⟩,
  ⟨``IntOps.sign, [v (0 : Int)], v (IntOps.sign (0 : Int))⟩,
  ⟨``IntOps.sign, [v (5 : Int)], v (IntOps.sign (5 : Int))⟩,
  ⟨``IntOps.sign, [v (-5 : Int)], v (IntOps.sign (-5 : Int))⟩,
  ⟨``IntOps.sign, [v (hugeInt : Int)], v (IntOps.sign (hugeInt : Int))⟩,
  ⟨``IntOps.sign, [v (-hugeInt : Int)], v (IntOps.sign (-hugeInt : Int))⟩,
  ⟨``IntOps.split, [v (0 : Int)], v (IntOps.split (0 : Int))⟩,
  ⟨``IntOps.split, [v (5 : Int)], v (IntOps.split (5 : Int))⟩,
  ⟨``IntOps.split, [v (-5 : Int)], v (IntOps.split (-5 : Int))⟩,
  ⟨``IntOps.split, [v (hugeInt : Int)], v (IntOps.split (hugeInt : Int))⟩,
  ⟨``IntOps.split, [v (-hugeInt : Int)], v (IntOps.split (-hugeInt : Int))⟩,
  ⟨``IntOps.ofNat, [v 0], v (IntOps.ofNat 0)⟩,
  ⟨``IntOps.ofNat, [v 5], v (IntOps.ofNat 5)⟩,
  ⟨``IntOps.ofNat, [v 9], v (IntOps.ofNat 9)⟩,
  ⟨``IntOps.pow, [v (-3 : Int), v 0], v (IntOps.pow (-3) 0)⟩,
  ⟨``IntOps.pow, [v (-3 : Int), v 3], v (IntOps.pow (-3) 3)⟩,
  ⟨``IntOps.pow, [v (-2 : Int), v 100], v (IntOps.pow (-2) 100)⟩,
  ⟨``IntOps.pow, [v (0 : Int), v 0], v (IntOps.pow (0) 0)⟩,
  ⟨``IntOps.shiftRight, [v (-9 : Int), v 1], v (IntOps.shiftRight (-9) 1)⟩,
  ⟨``IntOps.shiftRight, [v (9 : Int), v 1], v (IntOps.shiftRight (9) 1)⟩,
  ⟨``IntOps.shiftRight, [v (-1 : Int), v 5], v (IntOps.shiftRight (-1) 5)⟩,
  ⟨``IntOps.shiftRight, [v (-hugeInt : Int), v 70], v (IntOps.shiftRight (-hugeInt) 70)⟩,
  ⟨``IntOps.minusFortyTwo, [], v IntOps.minusFortyTwo⟩,
  ⟨``IntOps.clamp, [v (-1 : Int), v (1 : Int), v (5 : Int)], v (IntOps.clamp (-1) (1) (5))⟩,
  ⟨``IntOps.clamp, [v (-1 : Int), v (1 : Int), v (-5 : Int)], v (IntOps.clamp (-1) (1) (-5))⟩,
  ⟨``IntOps.clamp, [v (-1 : Int), v (1 : Int), v (0 : Int)], v (IntOps.clamp (-1) (1) (0))⟩,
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
  ⟨``sumSquares, [v 3, v huge], v (sumSquares 3 huge)⟩,
  ⟨``branch, [v 0], v (branch 0)⟩,
  ⟨``branch, [v 7], v (branch 7)⟩,
  ⟨``isEven, [v 10], v (isEven 10)⟩,
  ⟨``isEven, [v huge], v (isEven huge)⟩,
  ⟨``both, [v true, v false], v (both true false)⟩,
  ⟨``both, [v true, v true], v (both true true)⟩,
  ⟨``either, [v false, v true], v (either false true)⟩,
  ⟨``either, [v false, v false], v (either false false)⟩,
  ⟨``choose, [v true, v 1, v 2], v (choose true 1 2)⟩,
  ⟨``choose, [v false, v 1, v 2], v (choose false 1 2)⟩,
  ⟨``cmp, [v 3, v 3], v (cmp 3 3)⟩,
  ⟨``cmp, [v 4, v 4], v (cmp 4 4)⟩,
  ⟨``cmp, [v 4, v 3], v (cmp 4 3)⟩,
  ⟨``clamp, [v 10, v 20, v 5], v (clamp 10 20 5)⟩,
  ⟨``clamp, [v 10, v 20, v 25], v (clamp 10 20 25)⟩,
  ⟨``fib, [v 20], v (fib 20)⟩,
  ⟨``sumTo, [v 100000, v 0], v (sumTo 100000 0)⟩,
  ⟨``fibFast, [v 300], v (fibFast 300)⟩,
  ⟨``collatzSteps, [v 27, v 1000], v (collatzSteps 27 1000)⟩,
  ⟨``collatzSteps, [v 27, v 10], v (collatzSteps 27 10)⟩,
  ⟨``ackermann, [v 2, v 3], v (ackermann 2 3)⟩,
  ⟨``chain, [v 0, v 0], v (chain 0 0)⟩,
  ⟨``chain, [v 0, v 2], v (chain 0 2)⟩,
  ⟨``chain, [v 1, v 1], v (chain 1 1)⟩,
  ⟨``stepSum, [v 100000, v 0], v (stepSum 100000 0)⟩,
  ⟨``bigPlus, [v 1], v (bigPlus 1)⟩,
  ⟨``fib25Plus, [v 1], v (fib25Plus 1)⟩,
  ⟨``big, [], v big⟩,
  ⟨``isBigEven, [], v isBigEven⟩,
  ⟨``joined, [], v joined⟩,
  ⟨``Color.next, [v Color.blue], v (Color.next .blue)⟩,
  ⟨``Color.next, [v Color.red], v (Color.next .red)⟩,
  ⟨``Color.code, [v Color.green], v (Color.code .green)⟩,
  ⟨``Point.add, [v (Point.mk 1 2), v (Point.mk 30 40)], v (Point.add ⟨1, 2⟩ ⟨30, 40⟩)⟩,
  ⟨``Point.norm1, [v (Point.mk huge 2)], v (Point.norm1 ⟨huge, 2⟩)⟩,
  ⟨``Point.scale, [v 3, v (Point.mk 1 2)], v (Point.scale 3 ⟨1, 2⟩)⟩,
  ⟨``pair, [v 7], v (pair 7)⟩,
  ⟨``Shape.area, [v (Shape.rect 3 4)], v (Shape.area (.rect 3 4))⟩,
  ⟨``Shape.area, [v (Shape.circle 2)], v (Shape.area (.circle 2))⟩,
  ⟨``Shape.area, [v Shape.dot], v (Shape.area .dot)⟩,
  ⟨``Shape.grow, [v Shape.dot], v (Shape.grow .dot)⟩,
  ⟨``Shape.grow, [v (Shape.rect 1 1)], v (Shape.grow (.rect 1 1))⟩,
  ⟨``Tree.insert, [v Tree.leaf, v 5], v (Tree.insert .leaf 5)⟩,
  ⟨``Tree.insert, [v ((Tree.leaf.insert 5).insert 2), v 9], v (((Tree.leaf.insert 5).insert 2).insert 9)⟩,
  ⟨``Tree.sum, [v ((Tree.leaf.insert 5).insert 2)], v ((Tree.leaf.insert 5).insert 2).sum⟩,
  ⟨``Tree.depth, [v (((Tree.leaf.insert 1).insert 2).insert 3)], v (((Tree.leaf.insert 1).insert 2).insert 3).depth⟩,
  ⟨``firstAbove, [v 5], v (firstAbove 5)⟩,
  ⟨``firstAbove, [v 500], v (firstAbove 500)⟩,
  ⟨``flaggedScore, [v 9, v true], v (flaggedScore 9 true)⟩,
  ⟨``flaggedScore, [v 9, v false], v (flaggedScore 9 false)⟩,
  ⟨``toggledScore, [v 9, v true], v (toggledScore 9 true)⟩,
  ⟨``toggledScore, [v 9, v false], v (toggledScore 9 false)⟩,
  ⟨``addTwice, [v 5, v 1], v (addTwice 5 1)⟩,
  ⟨``composed, [v 4], v (composed 4)⟩,
  ⟨``partialCurried, [v 3], v (partialCurried 3)⟩,
  ⟨``gcdTwice, [v 12, v 18], v (gcdTwice 12 18)⟩,
  ⟨``doubleTree, [v ((Tree.leaf.insert 5).insert 2)], v (doubleTree ((Tree.leaf.insert 5).insert 2))⟩,
  ⟨``boolClosure, [v true, v 4], v (boolClosure true 4)⟩,
  ⟨``boolClosure, [v false, v 4], v (boolClosure false 4)⟩,
  ⟨``closureLoop, [v 1000, v 1], v (closureLoop 1000 1)⟩,
  ⟨``closureConst, [v 5], v (closureConst 5)⟩,
  ⟨``opApply, [v 6], v (opApply 6)⟩,
  ⟨``doubleAll, [v [1, 2, 3]], v (doubleAll [1, 2, 3])⟩,
  ⟨``evens, [v [1, 2, 3, 4, 5, 6]], v (evens [1, 2, 3, 4, 5, 6])⟩,
  ⟨``sumList, [v (List.range 1000)], v (sumList (List.range 1000))⟩,
  ⟨``rev, [v [3, 1, 2]], v (rev [3, 1, 2])⟩,
  ⟨``rev, [v ([] : List Nat)], v (rev [])⟩,
  ⟨``range, [v 5], v (range 5)⟩,
  ⟨``zipSum, [v [1, 2, 3], v [10, 20]], v (zipSum [1, 2, 3] [10, 20])⟩,
  ⟨``lengths, [v [[1], [], [1, 2, 3]]], v (lengths [[1], [], [1, 2, 3]])⟩,
  ⟨``maxOf, [v [3, 9, 2]], v (maxOf [3, 9, 2])⟩,
  ⟨``firstBig, [v [3, 11, 20]], v (firstBig [3, 11, 20])⟩,
  ⟨``firstBig, [v [3]], v (firstBig [3])⟩,
  ⟨``appendAll, [v [1, 2], v [3]], v (appendAll [1, 2] [3])⟩,
  ⟨``points, [v 4], v (points 4)⟩,
  ⟨``pipeline, [v 5], v (pipeline 5)⟩,
  ⟨``sortList, [v [5, 3, 8, 1, 4, 1]], v (sortList [5, 3, 8, 1, 4, 1])⟩,
  ⟨``pushTwice, [v 5], v (pushTwice 5)⟩,
  ⟨``zipSum, [v (List.range 3000), v (List.range 3000)], v (zipSum (List.range 3000) (List.range 3000))⟩
]

-- Not differential: these test the public layer, in public_test.rb.
def publicRoots : List Name :=
  [``Flagged.toggle, ``Meters.double, ``Segment.ofPoints, ``Segment.close, ``Segment.width, ``Pos.get, ``Shape.area, ``Account.charge]

def main : IO Unit := do
  let roots := (cases.map (·.fn) ++ publicRoots).eraseDups
  IO.println s!"\{\"roots\":{jsonList (roots.map (jsonStr ·.toString))},\"cases\":[\n{",\n".intercalate (cases.map Case.toJson)}\n]}"
