import Fixture

open Lean (Name)
open Fixture

-- Not covering scalar constructor fields (Bool, UInt*): the Ruby decoder reads object fields only.
class Observe (α : Type) where
  shape : String
  json : α → String

open Observe

def jsonList (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"
def jsonStr (s : String) : String := "\"" ++ s ++ "\""

instance : Observe Nat := ⟨jsonStr "nat", toString⟩
instance : Observe Bool := ⟨jsonStr "bool", fun b => if b then "true" else "false"⟩
instance [Observe α] : Observe (List α) := ⟨s!"\{\"list\":{shape α}}", fun xs => jsonList (xs.map json)⟩

def indShape (ctors : List (String × List String)) : String :=
  s!"\{\"ind\":{jsonList (ctors.map fun (n, fs) => jsonList [jsonStr n, jsonList fs])}}"
def ctorJson (name : String) (fields : List String := []) : String :=
  s!"\{\"ctor\":{jsonStr name},\"fields\":{jsonList fields}}"

instance [Observe α] : Observe (Option α) where
  shape := indShape [("none", []), ("some", [shape α])]
  json | none => ctorJson "none" | some a => ctorJson "some" [json a]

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

structure Val where
  shape : String
  json : String

def v [Observe α] (a : α) : Val := ⟨shape α, json a⟩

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
  ⟨``bigPlus, [v 1], v (bigPlus 1)⟩,
  ⟨``fib, [v 20], v (fib 20)⟩,
  ⟨``sumTo, [v 100000, v 0], v (sumTo 100000 0)⟩,
  ⟨``fibFast, [v 300], v (fibFast 300)⟩,
  ⟨``collatzSteps, [v 27, v 1000], v (collatzSteps 27 1000)⟩,
  ⟨``collatzSteps, [v 27, v 10], v (collatzSteps 27 10)⟩,
  ⟨``isEven, [v 10], v (isEven 10)⟩,
  ⟨``isEven, [v 7], v (isEven 7)⟩,
  ⟨``both, [v true, v false], v (both true false)⟩,
  ⟨``either, [v false, v true], v (either false true)⟩,
  ⟨``choose, [v true, v 1, v 2], v (choose true 1 2)⟩,
  ⟨``choose, [v false, v 1, v 2], v (choose false 1 2)⟩,
  ⟨``cmp, [v 3, v 3], v (cmp 3 3)⟩,
  ⟨``cmp, [v 4, v 3], v (cmp 4 3)⟩,
  ⟨``doubleAll, [v [1, 2, 3]], v (doubleAll [1, 2, 3])⟩,
  ⟨``evens, [v [1, 2, 3, 4, 5, 6]], v (evens [1, 2, 3, 4, 5, 6])⟩,
  ⟨``sumList, [v (List.range 1000)], v (sumList (List.range 1000))⟩,
  ⟨``rev, [v [3, 1, 2]], v (rev [3, 1, 2])⟩,
  ⟨``rev, [v ([] : List Nat)], v (rev [])⟩,
  ⟨``range, [v 5], v (range 5)⟩,
  ⟨``addAll, [v 10, v [1, 2]], v (addAll 10 [1, 2])⟩,
  ⟨``zipSum, [v [1, 2, 3], v [10, 20]], v (zipSum [1, 2, 3] [10, 20])⟩,
  ⟨``lengths, [v [[1], [], [1, 2, 3]]], v (lengths [[1], [], [1, 2, 3]])⟩,
  ⟨``maxOf, [v [3, 9, 2]], v (maxOf [3, 9, 2])⟩,
  ⟨``firstBig, [v [3, 11, 20]], v (firstBig [3, 11, 20])⟩,
  ⟨``firstBig, [v [3]], v (firstBig [3])⟩,
  ⟨``pipeline, [v 5], v (pipeline 5)⟩,
  ⟨``Color.next, [v Color.blue], v (Color.next .blue)⟩,
  ⟨``Color.code, [v Color.green], v (Color.code .green)⟩,
  ⟨``Point.add, [v (Point.mk 1 2), v (Point.mk 30 40)], v (Point.add ⟨1, 2⟩ ⟨30, 40⟩)⟩,
  ⟨``Point.norm1, [v (Point.mk huge 2)], v (Point.norm1 ⟨huge, 2⟩)⟩,
  ⟨``Point.scale, [v 3, v (Point.mk 1 2)], v (Point.scale 3 ⟨1, 2⟩)⟩,
  ⟨``points, [v 4], v (points 4)⟩,
  ⟨``Shape.area, [v (Shape.rect 3 4)], v (Shape.area (.rect 3 4))⟩,
  ⟨``Shape.area, [v (Shape.circle 2)], v (Shape.area (.circle 2))⟩,
  ⟨``Shape.grow, [v Shape.dot], v (Shape.grow .dot)⟩,
  ⟨``Shape.grow, [v (Shape.rect 1 1)], v (Shape.grow (.rect 1 1))⟩,
  ⟨``sortList, [v [5, 3, 8, 1, 4, 1]], v (sortList [5, 3, 8, 1, 4, 1])⟩
]

-- Not compared with native Lean: there `panic!` prints and returns a default.
def extraRoots : List Name := [``headBang, ``big]

def main : IO Unit := do
  let roots := (cases.map (·.fn) ++ extraRoots).eraseDups
  IO.println s!"\{\"roots\":{jsonList (roots.map (jsonStr ·.toString))},\"cases\":[\n{",\n".intercalate (cases.map Case.toJson)}\n]}"
