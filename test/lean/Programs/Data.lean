import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap

namespace Programs.Data

structure Emp where
  name : String
  dept : String
  pay : Nat
  deriving BEq, Hashable, Repr, Ord, Inhabited

private def staff (n : Nat) : Array Emp :=
  (Array.range n).map fun i => ⟨s!"e{i}", s!"d{i % 17}", (i * 7919) % 1000⟩

def topPaid (n : Nat) : String :=
  let top := (staff n).qsort (fun a b => a.pay > b.pay || (a.pay == b.pay && a.name < b.name)) |>.extract 0 5
  toString (top.map (·.name)).toList

def byDept (n : Nat) : String :=
  let m := (staff n).foldl (init := (∅ : Std.TreeMap String Nat)) fun m e => m.insert e.dept (m.getD e.dept 0 + e.pay)
  toString m.toList

def dedup (n : Nat) : String :=
  let xs := (List.range n).map (· * 31 % (n / 2 + 1))
  let ys := xs.eraseDups
  s!"{ys.length} {ys.take 5}"

def setOps (n : Nat) : String :=
  let a : Std.HashSet Nat := .ofList ((List.range n).map (· * 3))
  let b := (List.range n).map (· * 2)
  s!"{(b.filter a.contains).length} {(b.filter (!a.contains ·)).length}"

def sieve (n : Nat) : String := Id.run do
  let mut marks := Array.replicate (n + 1) true
  let mut count := 0
  for i in [2:n + 1] do
    if marks[i]! then
      count := count + 1
      let mut j := i * i
      while j ≤ n do
        marks := marks.set! j false
        j := j + i
  return toString count

def matrixMul (n : Nat) : String :=
  let a : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => Int.ofNat (i + j) - 3
  let c := a.map fun row => (Array.range n).map fun j => (List.range n).foldl (fun acc k => acc + row[k]! * a[k]![j]!) 0
  toString (c.foldl (fun acc row => acc + row.foldl (· + ·) 0) 0)

def binSearch (n : Nat) : String :=
  let xs := (Array.range n).map (· * 3)
  let hits := (List.range n).filter fun k => (xs.binSearch k (· < ·)).isSome
  toString hits.length

def grid (n : Nat) : String := Id.run do
  let mut rows : Array (Array Nat) := Array.replicate 8 #[]
  for i in [0:n] do
    rows := rows.modify (i % 8) (·.push i)
  return toString (rows.map (·.size)).toList

def showEmp (n : Nat) : String :=
  let e := (staff (n + 1))[n]!
  s!"{repr e} {hash e != 0} {compare e (staff 1)[0]! |>.isLE}"

def showStaff (n : Nat) : String := reprStr (staff n)

end Programs.Data
