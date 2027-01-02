import Fixture.Nested
import Fixture.Shared
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Time
import Lean.Data.Json

structure Receipt where
  total : Nat
  note : String

namespace Ledger
inductive Status where
  | draft | paid
end Ledger

namespace Clash
structure Item where
  n : Nat
end Clash

namespace Fixture

def add (a b : Nat) : Nat := a + b
def arith (a b : Nat) : Nat := a * b - a / (b + 1) + a % (b + 1)
def subSat (a b : Nat) : Nat := a - b
def divZero (a : Nat) : Nat := a / 0 + a % 0
def pow (a b : Nat) : Nat := a ^ b
def bits (a b : Nat) : Nat := (a &&& b) + (a ||| b) + (a ^^^ b) + (a <<< 3) + (a >>> 2)
def powMod (b e m : Nat) : Nat := Nat.powMod b e m
def trailingZeros (n : Nat) (i : Int) : Nat × Nat := (n.trailingZeros, i.trailingZeros)
def gcdLog (a b : Nat) : Nat := Nat.gcd a b + Nat.log2 a + Nat.pred a
def lt (a b : Nat) : Bool := a < b
def eq (a b : Nat) : Bool := a == b

@[noinline] def square (n : Nat) : Nat := n * n
def sumSquares (a b : Nat) : Nat := square a + square b

def branch (n : Nat) : Nat := if n = 0 then 1 else n
def isEven (n : Nat) : Bool := n % 2 == 0
def both (a b : Bool) : Bool := a && b
def either (a b : Bool) : Bool := a || b
def choose (b : Bool) (x y : Nat) : Nat := if b then x else y
def cmp (a b : Nat) : Bool := a < b || (a == b && !isEven a)
def clamp (lo hi n : Nat) : Nat := max lo (min hi n)

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def sumTo (n : Nat) (acc : Nat := 0) : Nat :=
  match n with
  | 0 => acc
  | n + 1 => sumTo n (acc + n + 1)

def fibFast (n : Nat) : Nat := go n 0 1
where
  go : Nat → Nat → Nat → Nat
    | 0, a, _ => a
    | n + 1, a, b => go n b (a + b)

def collatzSteps (n : Nat) (fuel : Nat := 1000) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if n ≤ 1 then 0
    else
      let next := if n % 2 == 0 then n / 2 else 3 * n + 1
      1 + collatzSteps next fuel

def ackermann : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)

def chain (a b : Nat) : Nat :=
  let y := (let x := if a = 0 then 1 else 2; if b = 0 then x else x + b)
  if y = 3 then y else y * 2

def stepSum (n acc : Nat) : Nat :=
  let x := if n % 2 = 0 then n else n + 1
  match n with
  | 0 => acc + x
  | n + 1 => stepSum n (acc + x)

def big : Nat := 2 ^ 128 + 7
def bigPlus (n : Nat) : Nat := big + n
def fib25 : Nat := fib 25
def fib25Plus (n : Nat) : Nat := fib25 + n
def isBigEven : Bool := isEven big

def joined : Nat :=
  let a := fib 7
  let b := if a > 10 then a + 1 else a + 2
  let c := if b > 20 then b * 2 else if b > 15 then b * 3 else b
  match c with
  | 0 => 1
  | k + 1 => if k > 3 then k else c + a

inductive Color where
  | red | green | blue

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

def Color.code : Color → Nat
  | .red => 1
  | .green => 20
  | .blue => 300

structure Point where
  x : Nat
  y : Nat

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
def Point.norm1 (p : Point) : Nat := p.x + p.y
def Point.scale (k : Nat) (p : Point) : Point := { p with x := k * p.x, y := k * p.y }
def pair (n : Nat) : Nat × Nat := (n, n * n)

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot

def Shape.area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h
  | .dot => 0

def Shape.grow : Shape → Shape
  | .circle r => .circle (r + 1)
  | .rect w h => .rect (w + 1) (h + 1)
  | .dot => .circle 1

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

def Tree.insert (t : Tree) (x : Nat) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

def Tree.depth : Tree → Nat
  | .leaf => 0
  | .node l _ r => max l.depth r.depth + 1

def firstAbove (k : Nat) : Option Nat := if k < 100 then some (k + 1) else none

structure Flagged where
  n : Nat
  on : Bool

@[noinline] def Flagged.mk' (n : Nat) (on : Bool) : Flagged := ⟨n, on⟩
def Flagged.score (f : Flagged) : Nat := if f.on then f.n else 0
def flaggedScore (n : Nat) (on : Bool) : Nat := (Flagged.mk' n on).score
@[noinline] def Flagged.toggle (f : Flagged) : Flagged := { f with on := !f.on }
def toggledScore (n : Nat) (on : Bool) : Nat := (Flagged.mk' n on).toggle.score

def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def idv {α : Type} (a : α) : α := a
def finVal (n : Nat) (i : Fin n) : Nat := i.val
@[noinline] def adder (k : Nat) : Nat → Nat := fun n => n + k
def addTwice (k x : Nat) : Nat := applyTwice (adder k) x
def compose (f g : Nat → Nat) : Nat → Nat := fun x => f (g x)
def composed (x : Nat) : Nat := compose (· * 3) (adder 10) x
@[noinline] def curried : Nat → Nat → Nat → Nat := fun a b c => a * 100 + b * 10 + c
def partialCurried (x : Nat) : Nat := applyTwice (curried 1 2) x
def gcdTwice (k x : Nat) : Nat := applyTwice (Nat.gcd k) x
def mapTree (f : Nat → Nat) : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node (mapTree f l) (f v) (mapTree f r)
def doubleTree (t : Tree) : Tree := mapTree (· * 2) t
def applyBool (f : Bool → Nat → Nat) (b : Bool) (n : Nat) : Nat := f b n
def boolClosure (b : Bool) (n : Nat) : Nat := applyBool (fun b n => if b then n else n + 1) b n
def applyN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => applyN f n (f x)
def closureLoop (n x : Nat) : Nat := applyN (adder 3) n x
def addOne : Nat → Nat := adder 1
def addOnePair : (Nat → Nat) × Nat := (adder 7, 3)
def closureConst (x : Nat) : Nat := addOne (addOnePair.1 (x + addOnePair.2))
structure Op where
  f : Nat → Nat
  k : Nat
@[noinline] def mkOp (k : Nat) : Op := ⟨(· * k), k⟩
def opApply (k : Nat) : Nat := (mkOp k).f (mkOp k).k

def doubleAll (xs : List Nat) : List Nat := xs.map (· * 2)
def evens (xs : List Nat) : List Nat := xs.filter (· % 2 == 0)
def sumList (xs : List Nat) : Nat := xs.foldl (· + ·) 0
def rev (xs : List Nat) : List Nat := xs.reverse
def range (n : Nat) : List Nat := List.range n
def zipSum (xs ys : List Nat) : List Nat := List.zipWith (· + ·) xs ys
def lengths (xss : List (List Nat)) : List Nat := xss.map List.length
def maxOf (xs : List Nat) : Nat := xs.foldl max 0
def firstBig (xs : List Nat) : Option Nat := xs.find? (· > 10)
def appendAll (xs ys : List Nat) : List Nat := xs ++ ys ++ xs
def points (n : Nat) : List Point := (List.range n).map fun i => ⟨i, i * i⟩
def applyAll (fs : List (Nat → Nat)) (x : Nat) : Nat := fs.foldl (fun acc f => f acc) x
def pipeline (x : Nat) : Nat := applyAll [(· + 1), (· * 3), adder 10, fun y => y - 2] x
def Tree.toList : Tree → List Nat
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList
def sortList (xs : List Nat) : List Nat := (xs.foldl Tree.insert .leaf).toList
@[noinline] def singleton (n : Nat) : Array Nat := #[n]
def pushTwice (n : Nat) : List Nat :=
  let a := singleton n
  (a.push 1).toList ++ (a.push 2).toList

def method (n : Nat) : Nat := n
def sum_squares (a b : Nat) : Nat := a + b

structure Meters where
  val : Nat

def Meters.double (m : Meters) : Meters := ⟨m.val * 2⟩

structure Segment where
  start : Point
  stop : Point
  closed : Bool

def Segment.ofPoints (a b : Point) : Segment := ⟨a, b, false⟩
def Segment.close (s : Segment) : Segment := { s with closed := true }
def Segment.width (s : Segment) : Nat := s.stop.x - s.start.x

structure Pos where
  n : Nat
  pos : n > 0

def Pos.get (p : Pos) : Nat := p.n

structure Clash where
  fooBar : Nat
  foo_bar : Nat
def Clash.sum (c : Clash) : Nat := c.fooBar + c.foo_bar
structure Shadow where
  to_h : Nat
def Shadow.get (s : Shadow) : Nat := s.to_h
structure Pt' where
  x : Nat
def incPt (p : Pt') : Pt' := ⟨p.x + 1⟩
structure Primed where
  x' : Nat
def Primed.get (p : Primed) : Nat := p.x'
structure Lydite where
  n : Nat
def lyditeN (l : Lydite) : Nat := l.n

structure Account where
  owner : Nat
  balance : Int
def Account.charge (a : Account) (amount : Int) : Account := { a with balance := a.balance - amount }

namespace IntOps

def arith (a b : Int) : Int := a * b - a + -b
def ediv (a b : Int) : Int := a / b
def emod (a b : Int) : Int := a % b
def tdiv (a b : Int) : Int := a.tdiv b
def tmod (a b : Int) : Int := a.tmod b
def fdiv (a b : Int) : Int := a.fdiv b
def fmod (a b : Int) : Int := a.fmod b
def lt (a b : Int) : Bool := a < b
def le (a b : Int) : Bool := a ≤ b
def eq (a b : Int) : Bool := a == b
def abs (a : Int) : Nat := a.natAbs
def toNat (a : Int) : Nat := a.toNat
def ofNat (n : Nat) : Int := n - 5
def sign (a : Int) : Int := a.sign
def pow (a : Int) (n : Nat) : Int := a ^ n
def split : Int → Nat
  | .ofNat n => n
  | .negSucc n => n + 1000
def minusFortyTwo : Int := -42
def shiftRight (a : Int) (n : Nat) : Int := a >>> n
def clamp (lo hi x : Int) : Int := max lo (min hi x)

end IntOps

namespace UIntOps

def arith8 (a b : UInt8) : UInt8 := a * b - a + b
def arith16 (a b : UInt16) : UInt16 := a * b - a + b
def arith32 (a b : UInt32) : UInt32 := a * b - a + b
def arith64 (a b : UInt64) : UInt64 := a * b - a + b
def arithSize (a b : USize) : USize := a * b - a + b
def divMod8 (a b : UInt8) : UInt8 := a / b + a % b
def divMod64 (a b : UInt64) : UInt64 := a / b + a % b
def bits8 (a b : UInt8) : UInt8 := (a &&& b) ^^^ (a ||| b) ^^^ ~~~a ^^^ -b
def bits64 (a b : UInt64) : UInt64 := (a &&& b) ^^^ (a ||| b) ^^^ ~~~a ^^^ -b
def shifts8 (a b : UInt8) : UInt8 := (a <<< b) ||| (a >>> b)
def shifts32 (a b : UInt32) : UInt32 := (a <<< b) ||| (a >>> b)
def shifts64 (a b : UInt64) : UInt64 := (a <<< b) ||| (a >>> b)
def lt16 (a b : UInt16) : Bool := a < b
def le32 (a b : UInt32) : Bool := a ≤ b
def eq64 (a b : UInt64) : Bool := a == b
def ofNat8 (n : Nat) : UInt8 := n.toUInt8
def ofNat64 (n : Nat) : UInt64 := n.toUInt64
def ofNatSize (n : Nat) : USize := n.toUSize
def toNat32 (a : UInt32) : Nat := a.toNat
def narrow (a : UInt64) : UInt8 := a.toUInt8
def narrow16 (a : UInt32) : UInt16 := a.toUInt16
def widen (a : UInt8) : UInt64 := a.toUInt64
def sizeTo32 (a : USize) : UInt32 := a.toUInt32
def log2 (a : UInt64) : UInt64 := a.log2
def ofBool (b : Bool) : UInt32 := b.toUInt32
def classify : UInt8 → Nat
  | 0 => 10
  | 255 => 20
  | _ => 30
def fnv1a (xs : List UInt8) : UInt64 :=
  xs.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037
def wordBits : Nat := System.Platform.numBits

end UIntOps

structure Pixel where
  r : UInt8
  g : UInt8
  wide : UInt64
  id : USize
  half : UInt16
  n : Nat
def Pixel.swap (p : Pixel) : Pixel := { p with r := p.g, g := p.r, wide := p.wide + 1, half := p.half + 1, id := p.id + 1 }

namespace Defaults

structure Stock where
  name : String
  price : Nat
  qty : Nat := 1
  total : Nat := price * qty
  note : Option String := none
  tag : String := "new"
  labels : List String := []
  sizes : Array Nat := #[]

def Stock.cost (s : Stock) : Nat := s.price * s.qty

inductive Discount where
  | none
  | percent (p : Nat)
  | half_off
  deriving Inhabited

structure Marker where

structure Cart where
  total : Nat
  discount : Discount := .none
  marker : Marker := {}
  promo : Discount := default

def Cart.pay (c : Cart) (extra : Discount := .none) : Nat :=
  [c.discount, extra].foldl (fun t d => match d with | .none => t | .percent p => t - t * p / 100 | .half_off => t / 2) c.total

def Cart.bump (c : Cart) (d : Discount := .percent 10) (e : Discount := .half_off) : Nat := Cart.pay { c with discount := d } e

def nat (a : Nat) (b : Nat := 5) : Nat := a + b
def extra (a : Nat) (more : List Nat := []) (seen : Array Nat := #[]) : Nat := a + more.length + seen.size
def computed (a : Nat) (b : Nat := 2 * 3 + 1) : Nat := a + b
def int (a : Int) (b : Int := -3) (c : Int := 4) : Int := a + b * c
def bool (a : Nat) (zero : Bool := true) : Nat := if zero then 0 else a
def wrapped (a : UInt8) (b : UInt8 := 300) : UInt8 := a + b
def middle (a : Nat := 1) (b : Nat) (c : Nat := 2) : Nat := a + b + c
def limit (n : Option Nat := some 10) : Nat := n.getD 100
def hint (b : Option Bool := some false) (s : Option String := some "hi") : String := s!"{b} {s}"
def lengths (xs : Option (List Nat) := some [1]) : Nat := (xs.getD []).length

structure Quota where
  owner : String
  cap : Option Nat := some 3
  label : Option String := some "basic"

structure Span (α : Type) where
  min : Option α := none
  max : Option α := none

structure Paging where
  page : Nat := 1
  per : Nat := 20
  sane : 0 < per := by decide

structure Named where
  name : String := "all"
  hidden : Bool := false

structure Search extends Named where
  hidden := true
  price : Span Nat := {}
  weight : Span Nat := { max := some 5 }
  paging : Paging := { page := 2 }
  discount : Discount := .percent 10

def search (n : Nat) (s : Search := {}) (t : Search := { name := "a#{b}", paging := {}, discount := .none }) : String :=
  s!"{n} " ++ ", ".intercalate ([s, t].map fun s =>
    s!"{s.name} {s.hidden} {s.price.min} {s.weight.max} {s.paging.page} {s.paging.per} {Cart.pay { total := 100 } s.discount}")
def searchByLean (n : Nat) : String := search n

inductive Rule where
  | all (rs : List Rule)
  | any (rs : List Rule)
  | is (p : Paging) (alt : Option Rule)
def Rule.size (r : Rule := .is {} (some (.all []))) (_s : Rule := .all [.any []]) : Nat := match r with
  | .all rs | .any rs => rs.length
  | .is p alt => p.per + alt.isSome.toNat

inductive Chain where
  | stop
  | link (n : Nat) (rest : Chain)
inductive Bush where
  | leaf
  | fork (l r : Bush)
def chainOf : Nat → Chain
  | 0 => .stop
  | n + 1 => .link n (chainOf n)
def bushOf : Nat → Bush
  | 0 => .leaf
  | n + 1 => .fork (bushOf n) (bushOf n)
def Chain.size : Chain → Nat
  | .stop => 0
  | .link _ rest => rest.size + 1
def Bush.size : Bush → Nat
  | .leaf => 1
  | .fork l r => l.size + r.size
def short (c : Chain := chainOf 3) (b : Bush := bushOf 2) : Nat := c.size + b.size
def deep (c : Chain := chainOf 3000) : Nat := c.size
def bushy (b : Bush := bushOf 21) : Nat := b.size

def quotaCap (q : Quota) : String := s!"{q.owner} {q.cap} {q.label}"
def dependent (a : Nat) (b : Nat := a) : Nat := a + b
def succ (a : Nat) (b : Nat := Nat.succ 4) : Nat := a + b
def text (xs : List String) (sep : String := ", ") (last : Char := '.') : String := (sep.intercalate xs).push last
def tricky (s : String) (quote : String := "\"#{x}\"\n語") (mark : Char := '語') (nul : Char := '\x00') : String := s ++ quote ++ mark.toString ++ nul.toString
def joined (a : String) (b : String := "x" ++ "y") : String := a ++ b

end Defaults

namespace Shop

structure Account where
  owner : Nat
  balance : Int
def Account.deposit (a : Account) (n : Nat) : Account := { a with balance := a.balance + n }

namespace inner
structure Tag where
  id : Nat
def Tag.next (t : Tag) : Tag := ⟨t.id + 1⟩
end inner

end Shop

structure Order.Line where
  qty : Nat
structure Order where
  first : Order.Line
  count : Nat
def Order.total (o : Order) : Nat := o.first.qty * o.count

structure Shop_Account where
  n : Nat
def bothAccounts (a : Shop.Account) (b : Shop_Account) : Nat := a.owner + b.n

namespace Arrays

def sum (xs : Array Nat) : Nat := xs.foldl (· + ·) 0
def double (xs : Array Nat) : Array Nat := xs.map (· * 2)
def size (xs : Array Nat) : Nat := xs.size
def evens (xs : Array Nat) : Array Nat := xs.filter (· % 2 == 0)
def setAt (xs : Array Nat) (i v : Nat) : Array Nat := xs.set! i v
def getOr (xs : Array Nat) (i : Nat) : Nat := xs.getD i 99
def getBang (xs : Array Nat) (i : Nat) : Nat := xs[i]!
def rowBang (g : Array (Array Nat)) (i : Nat) : Array Nat := g[i]!.push 1
def getOpt (xs : Array Nat) (i : Nat) : Option Nat := xs[i]?
def dropLast (xs : Array Nat) : Array Nat := xs.pop
def swapEnds (xs : Array Nat) : Array Nat := xs.swapIfInBounds 0 (xs.size - 1)
def inserted (xs : Array String) (i : Nat) : Array String × Array String := (xs.insertIdxIfInBounds i "new", xs)
def insertedInner (xs : Array (Array Nat)) (i : Nat) : Array (Array Nat) × Array (Array Nat) :=
  let ys := xs.insertIdxIfInBounds i #[9]
  (ys.modify 1 (·.push 1), xs)
def insertSort (xs : Array Nat) : Array Nat :=
  xs.foldl (fun acc x => acc.insertIdx! ((acc.findIdx? (x < ·)).getD acc.size) x) #[]
def rev (xs : Array Nat) : Array Nat := xs.reverse
def zeros (n : Nat) : Array Nat := Array.replicate n 0
def upTo (n : Nat) : Array Nat := Array.range n
def roundTrip (xs : List Nat) : List Nat := xs.toArray.toList
def append (xs ys : Array Nat) : Array Nat := xs ++ ys
def slice (xs : Array Nat) (a b : Nat) : Array Nat := xs.extract a b
def sorted (xs : Array Nat) : Array Nat := xs.qsort (· < ·)
def loopSum (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do s := s + x
  return s
def squares (n : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:n] do out := out.push (i * i)
  return out
-- Both results start from the same array: neither push may show up in the other.
def fork (xs : Array Nat) : Array Nat × Array Nat := (xs.push 1, xs.push 2)
def forkSet (xs : Array Nat) : Array Nat × Array Nat := (xs.set! 0 7, xs.set! 0 8)
def grid (n : Nat) : Array (Array Nat) := (Array.replicate n (Array.replicate n 0)).modify 0 (·.push 5)
def bumpRows (g : Array (Array Nat)) : Array (Array Nat) × Array (Array Nat) :=
  (g.map (·.push 1), g.modify 0 (·.set! 0 9))
def sieve (n : Nat) : Array Nat := Id.run do
  let mut prime := Array.replicate (n + 1) true
  let mut out := #[]
  for i in [2:n + 1] do
    if prime.getD i false then
      out := out.push i
      let mut j := i * i
      while j ≤ n do
        prime := prime.set! j false
        j := j + i
  return out

@[noinline] def callTwice (f : Nat → Array Nat) : Nat := (f 1).size * 10 + (f 2).size

def capturedTwice (n : Nat) : Nat :=
  let xs := (Array.range n).push 7
  callTwice fun k => xs.push k

@[noinline] def partialTwice (f : Nat → Nat → Array Nat) : Nat :=
  let g := f 0
  (g 1).size * 10 + (g 2).size

def capturedPartial (n : Nat) : Nat :=
  let xs := (Array.range n).push 7
  partialTwice fun a b => (xs.push a).push b

end Arrays

namespace Strings

def greet (name : String) : String := "Hello, " ++ name ++ "!"
def len (s : String) : Nat := s.length
def bytes (s : String) : Nat := s.utf8ByteSize
def eq (a b : String) : Bool := a == b
def lt (a b : String) : Bool := a < b
def exclaim (s : String) (c : Char) : String := (s.push c).push '!'
def numbered (n : Nat) (c : Char) : String := (toString n).push c
def ofChars (cs : List Char) : String := String.ofList cs
def quoted : String := "say \"hi\" #{not interpolated} \\ \n 日本語 🎉"
def controls : String := "tab\there\r\x00\x01\x7f\u0085 'single' end"
def repeated (s : String) (n : Nat) : String := (List.replicate n s).foldl (· ++ ·) ""
def isEmpty (s : String) : Bool := s == ""
def pick (b : Bool) : String := if b then "yes" else "no"
def initial (c : Char) : Char := if c == 'a' then 'A' else c
def codeOf (c : Char) : Nat := c.toNat

structure Person where
  name : String
  initial : Char
  age : Nat
def Person.rename (p : Person) (name : String) : Person := { p with name := name ++ "!" }

def showNat (n : Nat) : String := toString n
def showInt (i : Int) : String := toString i
def describe (name : String) (n : Nat) (ok : Bool) : String := s!"{name}: {n} ({ok})"
def showList (xs : List Nat) : String := toString xs
def showU8 (a : UInt8) : String := toString a
def firstOf (xs : List Nat) : Nat := xs.head!
def checked (n : Nat) : Nat := if n > 3 then panic! "too big" else n
def spec_price (n : Nat) : Nat := checked n + 1
def spec_1 (n : Nat) : Nat := (List.range n).foldl (fun a b => a + spec_price (b % 4)) 0
def _boxed (n : Nat) : Nat := checked n + 2
def _lam_1 (n : Nat) : Nat := _boxed n * 3
def _at_.limit (n : Nat) : Nat := checked n + (List.range 50).foldl (· + ·) 0
@[noinline] def «a.b» (n : Nat) : Nat := checked n
def dotted (n : Nat) : Nat := «a.b» n + 1
@[specialize, noinline] def _at_.twice (f : Nat → Nat) (n : Nat) : Nat := f (f (checked n))
def useTwice (n : Nat) : Nat := _at_.twice (· + n) n
def _at_.spec_1 (n : Nat) : Nat := (List.range n).foldl (fun a b => a + checked (b % 4)) 0
def _at_.Nat.add.spec_1 (n : Nat) : Nat := checked n + 4

end Strings

namespace Internals

open String.Internal in
def strings (s t : String) : List String :=
  [pushn s 'é' 3, pushn s 'x' 0, foldl (fun a c => a.push c |>.push '.') t s, capitalize s, trim s,
   intercalate s [t, s, t], intercalate s [], intercalate s [t], drop s 2, drop s (2 ^ 70), dropRight s 2,
   dropRight s 100]

open String.Internal in
def numbers (s t : String) : List Nat :=
  [(posOf s 'é').byteIdx, (posOf s 'z').byteIdx, offsetOfPos s ⟨0⟩, offsetOfPos s ⟨2⟩, offsetOfPos s ⟨3⟩,
   offsetOfPos s ⟨1000⟩, (nextWhile s Char.isAlpha ⟨0⟩).byteIdx, (nextWhile s Char.isWhitespace ⟨1⟩).byteIdx,
   (nextWhile s (fun _ => true) ⟨2⟩).byteIdx, (front s).toNat, (String.Pos.Raw.Internal.sub ⟨t.utf8ByteSize⟩ ⟨s.utf8ByteSize⟩).byteIdx,
   (String.Pos.Raw.Internal.min ⟨t.utf8ByteSize⟩ ⟨s.utf8ByteSize⟩).byteIdx]

open String.Internal in
def flags (s t : String) : List Bool :=
  [isEmpty s, isPrefixOf t s, isPrefixOf s s, any s Char.isDigit, any s (· == 'é'), contains s 'é', contains s ' ']

def shown (a : Float) (o : Option Nat) (xs : List (Option String × Float)) : String × String :=
  (reprStr a ++ reprStr (some a), toString (o, xs, some (some 1)))

end Internals

namespace Layout

open Std Format

-- Not a `Format` argument: a program of numbers reaches every constructor, nested in any order.
def build (code : List Nat) : Format :=
  code.foldl (init := [.nil]) (fun st n =>
    let k := n / 16
    match n % 16, st with
    | 0, st => .nil :: st
    | 1, st | 2, st => .line :: st
    | 3, st => .align (k % 2 == 0) :: st
    | 4, st => .text "a\nbé\n" :: st
    | 5, st => .text "" :: st
    | 6, st | 7, st => .text ("語".pushn 'x' (k % 9)) :: st
    | 8, f :: st => .nest (Int.ofNat (k % 7) - 2) f :: st
    | 9, f :: st => .tag k f :: st
    | 10, f :: st => .group f :: st
    | 11, f :: st => .fill f :: st
    | 12, f :: st => (f ++ f) :: st
    | _, f :: g :: st => (g ++ f) :: st
    | _, st => .line :: st) |>.reverse |> Format.join

def render (code : List Nat) (width indent column : Nat) : String :=
  (build code).pretty width indent column

inductive Item where
  | leaf
  | node (name : String) (at_ : Int) (kids : List Item) (extra : Option (Nat × Bool))
  deriving Repr

def item : Nat → Item
  | 0 => .leaf
  | n + 1 => .node (String.ofList (List.replicate n 'k')) (3 - n) (List.replicate (n % 4) (item n)) (if n % 2 == 0 then none else some (n, true))

def items (n : Nat) : String := reprStr (item n)

-- Not a short list only: Lean's own renderer recurses once per element.
def long (n : Nat) : Nat × UInt64 :=
  let s := reprStr (List.range n)
  (s.length, hash s)

def quoted (s : String) : String × String := (s.quote, reprStr [s.push '"', s.push '\''])

def decimal (n : Nat) (a : Int) : String := s!"{repr n}é{(repr n).pretty.push 'é'} {repr a} {repr (some a)} {(toString a).push '語'}"

end Layout

namespace Owned

def fork (s : String) : String :=
  let a := s.push 'x'
  let b := s.push 'y'
  a ++ b ++ s

def forkAppend (s t : String) : String := (s ++ t) ++ (s ++ "|") ++ s

def forkSet (s : String) : String := String.Pos.Raw.set s 0 'X' ++ String.Pos.Raw.set s 0 'Y' ++ s

def selfAppend (s : String) : String := let t := s.push '-'; t ++ t

def literal (n : Nat) : String := (List.range n).foldl (fun acc _ => acc.push 'a') "lit" ++ "lit"

@[noinline] def callTwice (f : Char → String) : String := f 'x' ++ f 'y'

def captured (s : String) : String :=
  let t := s.push '.'
  callTwice fun c => t.push c

def element (xs : Array String) : String := xs[0]!.push 'x' ++ xs[0]! ++ (xs.map (·.push '!'))[0]!

def field (p : String × Nat) : String := p.1.push 'x' ++ p.1.push 'y'

def stock : Array String := #["ab", "cd"].map (·.push '!')

def stockFrom (n : Nat) : Array String := if n == 0 then stock else #[]

def stockGrown (c : Char) : String := stock[0]!.push c ++ stock[0]!

def digits (n : Nat) (c : Char) : String := (toString n).push c ++ toString n

def join (s t : String) : String := s ++ t

def mapped (s : String) : String := s.map fun c => if c == 'a' then '語' else if c == 'é' then 'É' else c.toUpper

@[noinline] def grow (p : Array Nat × Nat) : Array Nat × Nat := (p.1.push p.2, p.2 + 1)

def growTwice (p : Array Nat × Nat) : List (Array Nat) := [(grow p).1, (grow p).1, p.1]

def sieve (n : Nat) : Array Nat := Id.run do
  let mut marks := Array.replicate (n + 1) true
  let mut found := #[]
  for i in [2:n + 1] do
    if marks[i]! then
      found := found.push i
      let mut j := i * i
      while j ≤ n do
        marks := marks.set! j false
        j := j + i
  return found

def table : Array (List (Array Nat)) := (List.range 3).toArray.map fun i => [#[i], #[i + 1]]

def tableRow (i : Nat) : List (Array Nat) := table[i]!

@[noinline] def keep (r : Array Nat) : Array Nat := r

@[noinline] def listed (n : Nat) : List (Array Nat) := [#[n]]

@[noinline] def arrayed (l : List (Array Nat)) : Array (Array Nat) := l.toArray

def fromList (n : Nat) : List (Array Nat) × Array (Array Nat) :=
  let l := listed n
  (l, (arrayed l).modify 0 (·.push 5))

@[noinline] def wrapped (s : String) : Option String := some s

def unwrapped (n : Nat) : Nat := Id.run do
  let mut s := ""
  for _ in [0:n] do
    match wrapped s with
    | some t => s := t ++ "x"
    | none => pure ()
  return s.length

def peeked (n : Nat) : Nat := Id.run do
  let mut rows : Array (Array Nat) := Array.replicate 4 #[]
  let mut seen := 0
  for i in [0:n] do
    seen := seen + (keep rows[i % 4]!).size
    rows := rows.modify (i % 4) (·.push i)
  return seen

def relisted (n : Nat) : List (Array Nat) × List (Array Nat) :=
  let xs := (List.range 4).map fun i => #[i, n]
  (xs, (Array.mk xs).toList.map (·.push 0))

def sortedBoth (xs : Array Nat) : Array Nat × Array Nat := (xs.qsort (· < ·), xs)

def Either : Bool → Type
  | true => Nat
  | false => Array Nat

-- Not a number on every path: `x` is an Array in the second branch, where its holders still count.
@[noinline] def growEither : (b : Bool) → Either b → Nat → List (Array Nat)
  | true, (x : Nat), n => [#[x + n, x]]
  | false, (x : Array Nat), n => [x.push n, x]

def eitherWay (n : Nat) : List (List (Array Nat)) :=
  [growEither true n 2, growEither false (Array.range n) 2]

structure Three where
  a : Array Nat
  b : Array Nat
  c : Array Nat

@[noinline] def bothGrown : Array Nat × Array Nat → Three
  | (a, b) => ⟨a.push 1, b.push 2, #[]⟩
@[noinline] def twoGrown : Three → Array Nat × Array Nat
  | { a, b, c := _ } => (a.push 1, b.push 2)

def unpacked (n : Nat) : List (Array Nat × Array Nat) × (Array Nat × Array Nat) × Array Nat :=
  let xs := Array.range n
  let kept := (Array.range n, xs)
  ([twoGrown (bothGrown (Array.range n, #[n])), twoGrown (bothGrown (xs, xs)), twoGrown (bothGrown kept),
    twoGrown ⟨xs, Array.range n, xs⟩], kept, xs)

def rows (n : Nat) : Array (Array Nat) := Id.run do
  let mut grid := Array.replicate n #[]
  for i in [0:n] do
    for j in [0:n] do
      grid := grid.modify j (·.push i)
  return grid.push grid[0]!

end Owned

namespace Text

def numbers (s : String) : List Bool × Option Nat × Option Int × String :=
  ([s.toSlice.isNat, s.toSlice.isInt], s.toNat?, s.toInt?, s.trimAscii.copy)
def splitBy (s sep : String) : List String := s.splitOn sep
def reversals (xs : List String) : List String × List String × List (List String) :=
  (xs.reverse, xs, [xs.reverse.reverse, (xs ++ xs).reverse, xs.filter (·.length > 1)])
def splitFrom (s sep : String) (b i j : Nat) : List String := String.splitOnAux s sep ⟨b⟩ ⟨i⟩ ⟨j⟩ ["r"]
def parted (s sep : String) : List String := (s.split sep).toList.map (·.copy)
def partedLines (s sep : String) : List (List String) :=
  (s.split "\n").toList.map fun line => (line.split sep).toArray.toList.map (·.copy)
-- A step stops the search anywhere: inside a separator, at its end, or past the last part.
def partedLater (s sep : String) (steps : Nat) : List String :=
  go steps (s.split sep)
where go : Nat → Std.Iter (α := _) String.Slice → List String
  | 0, it => it.toList.map (·.copy)
  | n + 1, it => match it.step with
    | .yield it part _ => part.copy :: go n it
    | .skip it _ => go n it
    | .done _ => []
def splitStart (s sep : String) (i : Nat) : List String := String.splitOnAux s sep ⟨i⟩ ⟨i⟩ 0 []
def _root_.String.splitOnAux_lean (n : Nat) : Nat := n + 1
def clash (n : Nat) : Nat × List String := (String.splitOnAux_lean n, "a,b".splitOn ",")
def trimmedFields (s : String) : List String := (s.splitOn ",").map (·.trimAscii.copy)
def replaced (s p r : String) : List String × Bool × Bool :=
  ([s.replace p r, s.replace "#{" "\\0", (s.toSlice.drop 1).replace (p.toSlice.drop 1) r, p.replace s r, s.replace 'a' r],
    s.contains p, (s.toSlice.drop 1).contains "#{")
section
local instance (priority := high) : String.ToSlice String := ⟨fun s => (s ++ "!").toSlice⟩
def replacedLoud (s p r : String) : String := s.replace p r
end
def charsAndStarts (s : String) (a : Nat) : List Char × List Bool :=
  let sl := (s.toSlice.drop a)
  (s.toList, (List.range (sl.utf8ByteSize + 2)).map fun i => String.Pos.Raw.isValidForSlice sl ⟨i⟩)

def upper (s : String) : String := s.toUpper
def capitalize (s : String) : String := s.capitalize
def shout (s : String) : String := s.map fun c => if c == 'é' then 'E' else c.toUpper
def words (s : String) : List String := s.splitOn " "
def fields (s : String) : List String := (s.split ',').toList.map (·.toString)
@[noinline] def bumped : Option Nat → Option Nat
  | some n => some (n + 1)
  | none => none
def parsedTwice (s : String) : List (Option Nat) :=
  let n := s.toNat?
  [bumped n, n, bumped n]
def natLit (s : String) : Option Nat × String := (Lean.Syntax.decodeNatLitVal? s, s.toName.toString)
def parseNat (s : String) : Option Nat := s.toNat?
def parseInt (s : String) : Option Int := s.toInt?
def chars (s : String) : List Char := s.toList
def reversed (s : String) : String := String.ofList s.toList.reverse
def walked (s : String) : List Nat × List Bool :=
  let vowels := Id.run do
    let mut n := 0
    for c in s.toList do
      if c == ',' then break
      if "aeiou".contains c then n := n + 1
    return n
  ([s.toList.countP Char.isDigit, s.toList.foldl (fun n c => n * 31 + c.toNat) 7, vowels],
    [s.toList.any (· == 'é'), s.toList.all Char.isAlpha, s.toList.contains 'b'])
@[noinline] def pairs : List Char → Nat → Nat
  | 'a' :: 'b' :: cs, n => pairs cs (n + 1)
  | _ :: cs, n => pairs cs n
  | [], n => n
@[noinline] def weigh : List Char → Nat
  | [] => 1
  | c :: cs => if c.isDigit then weigh cs * 2 else weigh cs + 1
def walkedByHand (s : String) : List Nat :=
  let cs := s.toList
  [pairs cs 0, weigh cs, pairs cs 10]
-- Not walks: the list, or part of it, is used for something else as well.
def walkedAndKept (s : String) : Nat × List Char := let cs := s.toList; (pairs cs 0, cs)
@[noinline] def fromComma : List Char → List Char
  | [] => []
  | c :: cs => if c == ',' then cs else fromComma cs
def afterComma (s : String) : List Char := fromComma s.toList
@[noinline] partial def again : List Char → Nat → Nat
  | [], n => n
  | c :: cs, n => if c == 'b' && n < 9 then again ['a', 'b'] (n + 5) else again cs (n + 1)
def restarted (s : String) : Nat := again s.toList 0
def filtered (s : String) : List Nat × String × List Char :=
  let cs := s.toList
  let digits := cs.filter Char.isDigit
  ([digits.length, (digits.map (·.toNat - 48)).foldl (· * 10 + ·) 0, (cs.filter (· != 'a')).countP Char.isAlpha],
    String.ofList ((cs.filter Char.isAlpha).map Char.toUpper), cs.filter (· != ','))
def mapped (s : String) : List String × List Nat := (s.toList.map toString, s.toList.map Char.toNat)
@[noinline] def without (p : Char → Bool) (cs : List Char) : List Char := cs.filter (!p ·)
def picked (s p : String) : String := String.ofList (without (fun c => p.contains c) s.toList)
@[noinline] def dropAs : List Char → List Char
  | [] => []
  | c :: cs => if c == 'a' then dropAs cs else c :: dropAs cs
def droppedByHand (s : String) : List Char := dropAs s.toList
-- Not an Array under construction: these return it unreversed, start from another list, or keep each step of it.
@[noinline] def upTo : List Char → List Char → List Char
  | c :: cs, acc => if c == ',' then acc else upTo cs (c :: acc)
  | [], acc => acc.reverse
def upToComma (s : String) : List Char := upTo s.toList []
@[noinline] def onto : List Char → List Char → List Char
  | c :: cs, acc => onto cs (c :: acc)
  | [], acc => acc.reverse
def ontoOther (s : String) : List Char × List Char := (onto s.toList ['x', 'y'], onto s.toList [])
@[noinline] def tails : List Char → List Char → List (List Char) → List (List Char)
  | c :: cs, acc, out => tails cs (c :: acc) (acc :: out)
  | [], acc, out => acc.reverse :: out
def allTails (s : String) : List (List Char) := tails s.toList [] []
-- Not a number, whatever the name says.
@[export fixture_to_nat] def boxedChar (c : Char) : Array Char := #[c]
@[extern "fixture_to_nat"] opaque boxedCharExtern (c : Char) : Array Char
@[noinline] def firstAndExtended : List (Array Char) → Array Char × Array Char
  | [] => (#[], #[])
  | a :: _ => (a, a.push '!')
def heldTwice (s : String) : Array Char × Array Char := firstAndExtended (s.toList.map boxedCharExtern)
@[noinline] def copies : List Char → Array Nat → List (Array Nat) → List (Array Nat)
  | [], _, acc => acc.reverse
  | _ :: cs, a, acc => copies cs a (a :: acc)
def copiesCounted (s : String) (a : Array Nat) : Array Nat := a.push (copies s.toList a []).length
def trimmed (s : String) : String := s.trimAscii.toString
def startsWith (s p : String) : Bool := s.startsWith p
def endsWith (s p : String) : Bool := s.endsWith p
def hasChar (s : String) (c : Char) : Bool := s.contains c
def anyDigit (s : String) : Bool := s.any Char.isDigit
def firstN (s : String) (n : Nat) : String := (s.take n).toString
def afterN (s : String) (n : Nat) : String := (s.drop n).toString
def swap (s a b : String) : String := s.replace a b
def ends (s : String) : Char × Char := (s.front, s.back)
def countA (s : String) : Nat := s.foldl (fun n c => if c == 'a' then n + 1 else n) 0
def before (a b : String) : Bool := compare a b == .lt
def order (a b : String) : Nat := match compare a b with | .lt => 0 | .eq => 1 | .gt => 2
def rawGet (s : String) (i : Nat) : Char := String.Pos.Raw.get s ⟨i⟩
def rawNext (s : String) (i : Nat) : Nat := (String.Pos.Raw.next s ⟨i⟩).byteIdx
def rawPrev (s : String) (i : Nat) : Nat := (String.Pos.Raw.prev s ⟨i⟩).byteIdx
def rawExtract (s : String) (b e : Nat) : String := String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩
def rawSet (s : String) (i : Nat) (c : Char) : String := String.Pos.Raw.set s ⟨i⟩ c

open Substring.Raw.Internal in
def rawSubstring (s : String) (n : Nat) : String :=
  let ss := s.toRawSubstring
  let d := drop ss n
  let t := takeWhile d (· != ' ')
  let e := extract ss ⟨1⟩ ⟨5⟩
  s!"{Substring.Raw.Internal.toString d}|{Substring.Raw.Internal.toString t}|{Substring.Raw.Internal.toString e}|{front d}|{isEmpty d}|{all t Char.isAlpha}|{beq t e}|{get d ⟨1⟩}|{(prev d ⟨3⟩).byteIdx}"

def escapedName (s : String) : String := ToString.toString (Lean.Name.mkStr (.mkStr .anonymous s) "x.y")
def rawValid (s : String) (i : Nat) : Bool := String.Pos.Raw.isValid s ⟨i⟩

end Text

namespace Maps

open Std

def distinct (xs : List Nat) : Nat := (HashSet.ofList xs).size
def freq (xs : List String) : List (String × Nat) :=
  (xs.foldl (fun (m : HashMap String Nat) x => m.insert x (m.getD x 0 + 1)) {}).toList
def squares (xs : List Nat) : List (Nat × Nat) := (HashMap.ofList (xs.map fun x => (x, x * x))).toList
def lookup (xs : List Nat) (k : Nat) : Option Nat := (HashMap.ofList (xs.map fun x => (x, x * x)))[k]?
def member (xs : List String) (k : String) : Bool := (HashSet.ofList xs).contains k
def without (xs : List Nat) (k : Nat) : List Nat := ((HashSet.ofList xs).erase k).toList
def upTo (n : Nat) : List Nat := ((List.range n).foldl (fun (s : HashSet Nat) x => s.insert (x * 7)) {}).toList
def hashNat (n : Nat) : UInt64 := hash n
def hashInt (i : Int) : UInt64 := hash i
def hashString (s : String) : UInt64 := hash s
def hashPair (a : Nat) (s : String) : UInt64 := hash (a, s)
def hashList (xs : List Nat) : UInt64 := hash xs
def hashMisc (b : Bool) (c : Char) (o : Option Nat) : UInt64 := mixHash (hash b) (mixHash (hash c) (hash o))

def bucket (h : UInt64) (mask : USize) : USize :=
  let h := h ^^^ (h >>> 32)
  (h ^^^ (h >>> 16)).toUSize &&& mask
def bucketSteps (h : UInt64) (mask : USize) : USize × UInt64 × UInt64 :=
  let a := h ^^^ (h >>> 32)
  let b := a ^^^ (a >>> 16)
  (b.toUSize &&& mask, a, b)
def notBucket (h : UInt64) (mask : USize) : USize :=
  let h := h ^^^ (h >>> 31)
  (h ^^^ (h >>> 16)).toUSize &&& mask

def groupBy (k : Nat) (xs : List Nat) : List (Nat × List Nat) :=
  (xs.foldl (fun (m : Std.TreeMap Nat (List Nat)) x => m.alter (x % k) fun o => some (x :: o.getD [])) {}).toList

end Maps

namespace Enums

inductive Level | low | midHigh | top
  deriving BEq, Inhabited

def Level.raise : Level → Level
  | .low => .midHigh
  | _ => .top
def rank (l : Level := .midHigh) : Nat := match l with | .low => 0 | .midHigh => 1 | .top => 2
def order (a b : Nat) : Ordering := compare a b
def flip (o : Ordering) : Ordering := o.swap
def tops (ls : List Level) : Array Level := (ls.filter (· == .top)).toArray
def maybe (l : Option Level) : Option Level := l.map Level.raise

structure Task where
  title : String
  level : Level
  done : Bool

def Task.escalate (t : Task) : Task := { t with level := t.level.raise }

inductive Odd | «class» | b
def Odd.id (o : Odd) : Odd := o

inductive Only | one
def Only.same (o : Only) : Only := match o with | .one => .one
def Only.pick (_ : Only) (l : Level := default) : Level := l

end Enums

namespace Tuples

def swap (p : Nat × String) : String × Nat := (p.2, p.1)
def rotate (t : Nat × Bool × String) : Bool × String × Nat := (t.2.1, t.2.2, t.1)
def leftNested (t : (Nat × Nat) × Nat) : Nat × (Nat × Nat) := (t.2, t.1)
def minMax (xs : List Nat) : Option (Nat × Nat) :=
  match xs with
  | [] => none
  | x :: rest => some (rest.foldl min x, rest.foldl max x)
def total (ps : List (String × Nat)) : Nat := ps.foldl (fun n p => n + p.2) 0
def zipped (xs : Array Nat) (ys : Array String) : Array (Nat × String) := xs.zip ys
def mixed (t : Bool × Option (Nat × String) × List (Nat × Bool)) :
    List (Nat × Bool) × Option (Nat × String) × Bool := (t.2.2, t.2.1, t.1)
def middle (t : Nat × (Nat × Nat) × Nat) : Nat := t.1 + t.2.1.1 + t.2.1.2 + t.2.2

structure Span where
  range : Nat × Nat
  label : Option (String × Nat)

def Span.width (s : Span) : Nat := s.range.2 - s.range.1
def Span.shift (s : Span) (d : Nat) : Span := { s with range := (s.range.1 + d, s.range.2 + d) }

end Tuples

namespace Variants

inductive Expr where
  | num : Int → Expr
  | add : Expr → Expr → Expr
  | neg (e : Expr)
  | sum (terms : List Expr)

def Expr.eval : Expr → Int
  | .num n => n
  | .add a b => a.eval + b.eval
  | .neg e => -e.eval
  | .sum ts => ts.foldl (fun n t => n + t.eval) 0

def Expr.double (e : Expr) : Expr := .add e e

inductive Event where
  | key (code : UInt8) (shift : Bool)
  | text (s : String) (at_ : Option Nat)
  | quit

def Event.describe : Event → String
  | .key c s => s!"key {c} {s}"
  | .text s p => s!"text {s} {p.getD 0}"
  | .quit => "quit"

def Event.upper : Event → Event
  | .key c _ => .key c true
  | e => e

def firstQuit (es : Array Event) : Option Nat := es.findIdx? fun | .quit => true | _ => false

structure Log where
  last : Event
  shapes : List Shape

def Log.area (l : Log) : Nat := l.shapes.foldl (fun n s => n + s.area) 0

inductive Half where
  | whole (n : Nat)
  | part (f : Nat → Nat)

def Half.count : Half → Nat
  | .whole n => n
  | .part _ => 0

def Half.next (h : Half) : Nat := h.count + 1

inductive Pair.Kind where
  | one (n : Nat)
  | none

structure Pair_Kind where
  n : Nat

def bothKinds (k : Pair.Kind) (s : Pair_Kind) : Nat := match k with | .one n => n + s.n | .none => s.n

inductive Rose where
  | node (label : String) (kids : List Rose)

partial def Rose.labels : Rose → List String
  | .node l ks => l :: ks.flatMap Rose.labels
def Rose.leaf (s : String) : Rose := .node s []

inductive Wrap where
  | mk (n : Nat)

def Wrap.bump : Wrap → Wrap
  | .mk n => .mk (n + 1)

end Variants

namespace Errors

def parse (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not a number: {s}"

inductive Problem where
  | empty
  | tooLong (max : Nat)

def checked (r : String) (max : Nat := 3) : Except Problem String :=
  if r.isEmpty then .error .empty else if r.length > max then .error (.tooLong max) else .ok r

def half (n : Nat) : Except Nat (Option Nat) :=
  if n % 2 == 1 then .error n else .ok (if n == 0 then none else some (n / 2))

def sumAll (xs : List String) : Except String Nat := xs.foldlM (fun n s => (n + ·) <$> parse s) 0

def flag (b : Bool) : Except Bool Bool := if b then .ok b else .error b

def nested (n : Nat) : Except String (Except String Nat) := .ok (.ok n)

def validate (n : Nat) : Except String Unit := if n > 3 then .error s!"too big: {n}" else .ok ()

def nothing (_ : Unit) : Unit := ()

def units (n : Nat) (u : Unit := ()) : List Unit × Nat := (List.replicate n u, n)

structure Marked where
  n : Nat
  u : Unit

def Marked.check (m : Marked) : Except Unit Marked := if m.n == 0 then .error m.u else .ok { m with n := m.n - 1 }

@[noinline] def mustBeSmall (n : Nat) : Unit := if n > 3 then panic! "too big" else ()

def maybeUnit (b : Bool) : Option Unit := if b then some () else none

def badError (n : Nat) : Except (Option (Option Nat)) Nat := .ok n

end Errors

namespace Aliases

abbrev UserId := Nat
abbrev Names := List String
abbrev Result := Except String
abbrev Lookup := UserId → Option String
abbrev Table (α : Type) := Array (UserId × α)
def Opaque := Nat

def next (id : UserId) : UserId := id + 1

def join (names : Names) (sep : String) : String := sep.intercalate names

def find (t : Table String) : Lookup := fun id => (t.find? (·.1 == id)).map (·.2)

def parse (s : String) : Result UserId :=
  match s.toNat? with
  | some n => .ok n
  | none => .error "not an id"

def hidden (n : Nat) : Opaque := n

structure User where
  id : UserId
  names : Names

abbrev Member := User
abbrev Outcome (α : Type) := Except Member α
abbrev Curried := UserId → Names → Result Member

def rename (m : Member) (name : String) : Outcome Member :=
  if name.isEmpty then .error m else .ok { m with names := name :: m.names }

def build : Curried := fun id names => if names.isEmpty then .error "no names" else .ok { id, names }

def viaId (n : UserId) : Id UserId := n + 1

def takes (f : Lookup) : Nat := (f 0).elim 0 (·.length)

end Aliases

namespace Floats

def arith (a b : Float) : Float := (a + b) * (a - b) / b - -a
def lt (a b : Float) : Bool := a < b
def le (a b : Float) : Bool := a ≤ b
def eq (a b : Float) : Bool := a == b
def maxOf (a b : Float) : List Float := [max a b, min a b, a.maximumNumber b, a.minimumNumber b]
def show_ (a : Float) : String := toString a
def literal (a : Float) : Float := a * 1.5 + 2.5e-3 - 1e21 + 0.1
def ofNat (n : Nat) : Float := n.toFloat
def ofInt (i : Int) : Float := Float.ofInt i
def ofU8 (a : UInt8) : Float := a.toFloat
def ofU64 (a : UInt64) : Float := a.toFloat
def toU8 (a : Float) : UInt8 := a.toUInt8
def toU64 (a : Float) : UInt64 := a.toUInt64
def toSize (a : Float) : USize := a.toUSize
def classify (a : Float) : Nat := (if a.isNaN then 1 else 0) + (if a.isFinite then 2 else 0) + (if a.isInf then 4 else 0)
def bits (a : Float) : UInt64 := a.toBits
def ofBits (a : UInt64) : Float := Float.ofBits a
def scale (a : Float) (i : Int) : Float := a.scaleB i
def split (a : Float) : Float × Int := a.frExp
def roots (a : Float) : List Float := [a.sqrt, a.abs]
def cube (a : Float) : Float := a.cbrt
def whole (a : Float) : List Float := [a.ceil, a.floor, a.round]
def trig (a : Float) : List Float := [a.sin, a.cos, a.tan, a.atan, a.sinh, a.cosh, a.tanh, a.asinh]
def inverse (a : Float) : List Float := [a.asin, a.acos, a.acosh, a.atanh]
def logs (a : Float) : List Float := [a.log, a.log2, a.log10, a.exp, a.exp2]
def power (a b : Float) : List Float := [a.pow b, a ^ b, Float.atan2 a b]
def mean (xs : Array Float) : Option Float := if xs.isEmpty then none else some (xs.foldl (· + ·) 0 / xs.size.toFloat)

def packedScale (xs : Array Float) (k : Float) : Array Float × Array Float := Id.run do
  let mut a := FloatArray.mk xs
  let before := a
  for i in [0:a.size] do
    a := a.set! i (a.get! i * k)
  a := a.push k
  return (a.data, before.data)

def packedSum (xs : FloatArray) : Float := xs.foldl (· + ·) 0

def packedGrow (n : Nat) : Nat := Id.run do
  let mut fa := FloatArray.empty
  for i in [0:n] do
    fa := FloatArray.mk (fa.data.push i.toFloat)
  return fa.size

def packedAt (xs : FloatArray) (i : Nat) : Float := xs.get! i

def packedOf (n : Nat) : FloatArray := FloatArray.mk ((List.range n).toArray.map Nat.toFloat)

structure Vec where
  x : Float
  y : Float
  label : String

def Vec.scale (v : Vec) (k : Float) : Vec := { v with x := v.x * k, y := v.y * k }
def Vec.norm (v : Vec) : Float := (v.x * v.x + v.y * v.y).sqrt
def halve (a : Float) : Except String Float := if a.isNaN then .error "nan" else .ok (a / 2)

end Floats

namespace Staff

structure Named where
  name : String
  tag : Nat := 1

structure Employee extends Named where
  salary : Nat
  tag := 7

structure Manager extends Employee where
  reports : List String := []
  level : UInt8

structure Positive where
  n : Nat
  pos : n > 0

structure Counted extends Positive where
  label : String

structure Bounded extends Positive where
  cap : Nat
  within : n ≤ cap

structure Lineup where
  ids : List Nat
  distinct : ids.Pairwise (· ≠ ·)

structure Rung where
  n : Nat
  reached : 0 < ackermann 1 n

def Rung.up (r : Rung) : Nat := r.n + 1

def Lineup.push (l : Lineup) (x : Nat) : Lineup :=
  if h : ∀ y ∈ l.ids, x ≠ y then ⟨x :: l.ids, .cons h l.distinct⟩ else l

def Employee.raise (e : Employee) (pct : Nat) : Employee := { e with salary := e.salary * (100 + pct) / 100 }
def Employee.promote (e : Employee) : Manager := { e with reports := [e.name], level := 2 }
def Manager.demote (m : Manager) : Employee := m.toEmployee
def Counted.bump (c : Counted) : Counted := { c with n := c.n + 1, pos := by omega }
def Bounded.room (b : Bounded) : Nat := b.cap - b.n

end Staff

namespace Singles

def f (a : Float) : Float32 := a.toFloat32
def arith (a b : Float) : List Float := [f a + f b, f a - f b, f a * f b, f a / f b, -f a].map (·.toFloat)
def cmp (a b : Float) : List Bool := [f a < f b, f a ≤ f b, f a == f b]
def pick (a b : Float) : List Float := [max (f a) (f b), min (f a) (f b), (f a).maximumNumber (f b), (f a).minimumNumber (f b)].map (·.toFloat)
def show_ (a : Float) : String := toString (f a)
def bits (a : Float) : UInt32 := (f a).toBits
def ofBits (u : UInt32) : Float := (Float32.ofBits u).toFloat
def classify (a : Float) : Nat := (if (f a).isNaN then 1 else 0) + (if (f a).isFinite then 2 else 0) + (if (f a).isInf then 4 else 0)
def toUInts (a : Float) : List Nat := [(f a).toUInt8.toNat, (f a).toUInt16.toNat, (f a).toUInt32.toNat, (f a).toUInt64.toNat, (f a).toUSize.toNat]
def toInts (a : Float) : List Int := [(f a).toInt8.toInt, (f a).toInt16.toInt, (f a).toInt32.toInt, (f a).toInt64.toInt, (f a).toISize.toInt]
def ofInts (n : Nat) : List Float :=
  [n.toUInt8.toFloat32, n.toUInt16.toFloat32, n.toUInt32.toFloat32, n.toUInt64.toFloat32, n.toUSize.toFloat32,
   n.toInt8.toFloat32, n.toInt16.toFloat32, n.toInt32.toFloat32, n.toInt64.toFloat32, n.toISize.toFloat32,
   n.toFloat32, (Int.negSucc n).toFloat32 ].map (·.toFloat)
def literal (a : Float) : Float := (f a * 1.5 + 2.5e-3 - 0.1).toFloat
def split (a : Float) : Float × Int := let (m, e) := (f a).frExp; (m.toFloat, e)
def scale (a : Float) (i : Int) : Float := ((f a).scaleB i).toFloat
def whole (a : Float) : List Float := [(f a).sqrt, (f a).abs, (f a).ceil, (f a).floor, (f a).round, (f a).cbrt].map (·.toFloat)
def math (a : Float) : List Float :=
  let x := f a
  [x.sin, x.cos, x.tan, x.atan, x.sinh, x.cosh, x.tanh, x.asinh, x.exp, x.exp2, x.log, x.log2, x.log10,
   x.asin, x.acos, x.acosh, x.atanh].map (·.toFloat)
def power (a b : Float) : List Float := [(f a).pow (f b), Float32.atan2 (f a) (f b)].map (·.toFloat)
def fused (a b c : Float) : Float × Float := (((f a).fma (f b) (f c)).toFloat, a.fma b c)
def mean (xs : Array Float32) : Float32 := xs.foldl (· + ·) 0 / xs.size.toFloat32
def widen (x : Float32) : Float := x.toFloat

structure Sample where
  level : Float32
  gain : Float32
  channel : UInt8

def Sample.boost (s : Sample) (k : Float32) : Sample := { s with level := s.level * k, gain := s.gain + 1 }

end Singles

namespace Fins

abbrev Hour := Fin 24

structure Slot where
  day : Fin 7
  hour : Hour

def next (i : Fin 10) : Fin 10 := i + 1
def pick (xs : Array String) (i : Fin 3) : Option String := xs[i.val]?
def later (h : Hour) (by_ : Fin 24 := 1) : Hour := h + by_
def computed (i : Fin (2 * 3)) : Nat := i.val
def all (is : List (Fin 4)) : Nat := is.foldl (· + ·.val) 0
def last : Fin 5 := Fin.last 4
def Slot.shift (s : Slot) : Slot := { s with day := s.day + 1, hour := s.hour + 23 }
def empty (i : Fin 0) : Nat := i.val
def at_ (xs : Array String) (i : Fin xs.size) : String := xs[i]
def item (xs : List Nat) (i : Fin xs.length) : Nat := xs[i]
def window (n : Nat) (i : Fin n) (j : Fin (n + 1)) : Nat := i.val + j.val
def positive (xs : Array Nat) (i : Fin xs.size) (h : xs[i] > 0) : Nat := xs[i]
def same (xs : Array Nat) (i : Fin xs.size) : Fin xs.size := i

end Fins

namespace Vectors

abbrev Pair := Vector Nat (1 + 1)

structure Seg where
  ends : Vector Int 2

def sum (v : Vector Nat 3) : Nat := v[0] + v[1] + v[2]
def make (n : Nat) : Vector Nat 2 := #v[n, n + 1]
def push (v : Vector String 2) (s : String) : Vector String 3 := v.push s
def swap (p : Pair) : Pair := #v[p[1], p[0]]
def Seg.width (s : Seg) : Int := s.ends[1] - s.ends[0]
def first (v : Option (Vector Nat 1)) : Nat := v.map (·[0]) |>.getD 7
def rows (vs : List (Vector Nat 2)) : Nat := vs.foldl (fun a v => a + v[0] * v[1]) 0
def sized (n : Nat) (v : Vector Nat n) : Nat := v.size
def rev (n : Nat) (v : Vector String n) : Vector String n := v.reverse
def zip (n : Nat) (a b : Vector Nat n) : Vector Nat n := a.zipWith (· + ·) b
def grow (n : Nat) (v : Vector Nat n) : Vector Nat (n + 1) := v.push 0
def maybe (n : Nat) (v : Option (Vector Nat n)) : Nat := v.map (·.size) |>.getD 0
def indexes (n : Nat) : Vector (Fin (n + 1)) n := Vector.ofFn fun i => i.castSucc
abbrev Row (n : Nat) := Vector Nat n
def flip (n : Nat) (v : Row n) : Row n := v.reverse
def flipSome (n : Nat) (v : Row n) : Option (Row n) := some v.reverse
abbrev Rows (n : Nat) := Option (Vector Nat n)
def ones (n : Nat) : Rows n := if n == 0 then none else some (Vector.replicate n 1)
abbrev RowOpt (n : Nat) := Option (Row n)
def twos (n : Nat) : RowOpt n := some (Vector.replicate n 2)
def maybeRow (n : Nat) (v : RowOpt n) : Nat := v.map (·.toList.sum) |>.getD 0
def maybeAt (n : Nat) (i : Option (Fin n) := none) : Nat := i.map (·.val) |>.getD n
def allRows (n : Nat) (vs : List (Vector Nat n)) : Nat := vs.length
abbrev Reader (α : Type) := α → Nat
def reader (n : Nat) : Reader (Fin n) := fun i => i.val

end Vectors

namespace Proofs

abbrev PosNat := { n : Nat // n > 0 }
def Even := { n : Nat // n % 2 = 0 }

def pred (n : PosNat) : Nat := n.val - 1
def name (s : { s : String // s.length ≤ 3 ∧ s ≠ "" }) : String := s.val ++ "!"
def sorted (xs : { xs : Array Nat // xs.size ≥ 2 }) : Nat := xs.val[0]! + xs.val[1]!
def mk (n : Nat) : PosNat := ⟨n + 1, Nat.succ_pos n⟩
def atIdx (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := xs[i]
def span (lo hi : Nat) (_ : lo ≤ hi) (k : Nat) : Nat := hi - lo + k
def ratio (a b : Nat) (_ : b ≠ 0 := by decide) : Nat := a / b
def firstOf (n : Nat) (h : n > 0) : Fin n := ⟨0, h⟩
def noCheck (f : Nat → Nat) (_ : ∀ n, f n ≥ n) : Nat := f 0
def total (ns : List PosNat) (extra : Option PosNat) : Nat := ns.foldl (· + ·.val) (extra.map (·.val) |>.getD 0)
def both (a b : PosNat) : PosNat := ⟨a.val + b.val, Nat.add_pos_left a.property _⟩
def Odd (n : Nat) : Prop := n % 2 = 1
noncomputable instance : DecidablePred Odd := fun _ => Classical.propDecidable _
def noncomputableCheck (n : { n : Nat // Odd n }) : Nat := n.val
def long (n : { n : Nat // n > 0 ∧ n < 1000000000000 ∧ n % 2 = 0 ∧ n % 3 = 0 ∧ n % 5 = 0 ∧ n % 7 = 0 ∧ n % 11 = 0 ∧ n % 13 = 0 ∧ n % 17 = 0 }) : Nat := n.val
def hidden (e : Even) : Nat := e.val

structure Stock where
  item : String
  count : PosNat
  sizes : List { n : Nat // n < 5 }

structure Range where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  label : String := "r"
  short : hi - lo < 100 ∧ label.length < 5 := by decide

def Range.width (r : Range) : Nat := r.hi - r.lo
def Range.grow (r : Range) (h : r.hi - r.lo < 99) : Range :=
  { r with hi := r.hi + 1, ordered := Nat.le_succ_of_le r.ordered, short := ⟨by omega, r.short.2⟩ }
def Range.unit (n : Nat) : Range := { lo := n, hi := n, ordered := Nat.le_refl n, short := ⟨by omega, by decide⟩ }

inductive Token where
  | word (s : String) (h : s ≠ "")
  | num (n : Nat)

def Token.size : Token → Nat
  | .word s _ => s.length
  | .num n => n

structure Opaque where
  n : Nat
  h : ∀ m, m + n ≥ n

def Opaque.get (o : Opaque) : Nat := o.n

def Stock.take (s : Stock) : Stock := { s with count := ⟨s.count.val + 1, Nat.succ_pos _⟩, sizes := s.sizes.drop 1 }
def undecidable (f : { n : Nat // ∀ m, m + n ≥ n }) : Nat := f.val

end Proofs

namespace Containers

def orZero (a : Option Nat) : Nat := a.getD 0
def find (xs : List Nat) (x : Nat) : Option Nat := xs.find? (· > x)
def flag (b : Option Bool) : Option Bool := b.map (!·)
def bump (n : Nat) (by_ : Option Nat := none) : Nat := n + by_.getD 1
def shout (names : List String) : List String := names.map (· ++ "!")
def letters (cs : Array Char) : String := String.ofList cs.toList
def firsts (xs : List (Option Nat)) : Array Nat := (xs.filterMap id).toArray
def maybeAll (xs : Option (Array Nat)) : Nat := (xs.getD #[]).foldl (· + ·) 0
def pushTwice (xs : Array Nat) : Array Nat := (xs.push 1).push 2
def shift (ps : List Point) (d : Nat) : List Point := ps.map fun p => ⟨p.x + d, p.y + d⟩
def nested (x : Option (Option Nat)) : Nat := (x.getD none).getD 0

structure Basket where
  owner : Option String
  items : Array Nat
  tags : List String

def Basket.add (b : Basket) (n : Nat) : Basket := { b with items := b.items.push n }
def Basket.total (b : Basket) : Nat := b.items.foldl (· + ·) 0

end Containers

namespace Thunks

inductive Lazy where
  | nil
  | cons (head : Nat) (tail : Thunk Lazy)
  deriving Inhabited

partial def Lazy.from (n limit : Nat) : Lazy :=
  if n < limit then .cons n (Thunk.mk fun _ => Lazy.from (n + 1) limit) else .nil

partial def Lazy.toList : Lazy → List Nat
  | .nil => []
  | .cons h t => h :: t.get.toList

def twice (n : Nat) : Nat := let t := Thunk.mk fun _ => n + 1; t.get + t.get
def pure (n : Nat) : Nat := (Thunk.pure n).get
def mapped (n : Nat) : Nat := ((Thunk.mk fun _ => n * 2).map (· + 1)).get
def bound (n : Nat) : Nat := ((Thunk.mk fun _ => n).bind fun m => Thunk.pure (m + n)).get
def stream (n : Nat) : List Nat := (Lazy.from 0 n).toList
def shared (xs : Array Nat) : Array Nat × Array Nat × Array Nat :=
  let t := Thunk.mk fun _ => xs.push 1
  (t.get.push 2, t.get.push 3, (Thunk.pure xs).get.push 4)
def text (s : String) : String × String := let t := Thunk.mk fun _ => s ++ "!"; (t.get ++ "a", t.get ++ "b")
def unforced (n : Nat) (t : Thunk Nat := Thunk.mk fun _ => panic! "forced") : Nat := if n == 0 then t.get else n

end Thunks

namespace Generics

structure Box (α : Type) where
  val : α

structure Pair (α β : Type) where
  fst : α
  snd : β
  tags : List α

structure Crate (α : Type) where
  item : α
  count : Nat := 1
  spares : List α := []
  label : Option α := none

structure Shelf where
  name : String
  box : Box Nat
  tags : Box (Array String)

def Box.get (b : Box Nat) : Nat := b.val + 1
def Box.wrap (s : String) : Box String := ⟨s ++ "!"⟩
def Box.map (b : Box String) : Box Nat := ⟨b.val.length⟩
def Box.flag (b : Box Bool) (c : Box UInt8) (f : Box Float) : Box Bool × Box UInt8 × Box Float := (⟨!b.val⟩, ⟨c.val + 1⟩, ⟨f.val * 2⟩)
def Box.nested (b : Box (Box Nat)) : Box (Box Nat) := ⟨⟨b.val.val * 2⟩⟩
def Box.items (b : Box (Array String)) : Box (Array String) := ⟨b.val.push "x"⟩
def Pair.swap (p : Pair Nat String) : Pair String Nat := ⟨p.snd, p.fst, p.tags.map toString⟩
def Pair.all (ps : List (Pair Nat Bool)) (extra : Option (Box Nat)) : Nat :=
  ps.foldl (fun acc p => acc + p.fst + p.tags.length) (extra.map (·.val) |>.getD 0)
def Crate.total (c : Crate Nat) : Nat := c.item * c.count + c.spares.length + c.label.getD 0
def Shelf.grow (s : Shelf) : Shelf := { s with box := ⟨s.box.val + 1⟩, tags := ⟨s.tags.val.push s.name⟩ }

inductive Tree.{u} (α : Type u) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)

def Tree.toList {α : Type _} : Tree α → List α
  | leaf => []
  | node l v r => l.toList ++ v :: r.toList
def Tree.insert (t : Tree Nat) (x : Nat) : Tree Nat := match t with
  | leaf => .node .leaf x .leaf
  | node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)
def Tree.items (t : Tree Nat) : List Nat := t.toList
def Tree.build (xs : List Nat) : Tree Nat := xs.foldl (·.insert ·) .leaf
def Tree.shout : Tree String → Tree String
  | leaf => leaf
  | node l v r => .node l.shout (v ++ "!") r.shout
def Tree.nested (t : Tree (Tree Nat)) : Nat := (t.toList.flatMap (·.toList)).sum
def Tree.bytes (t : Tree UInt8) (f : Tree Float) (b : Tree Bool) : List UInt8 × List Float × List Bool :=
  (t.toList, f.toList, b.toList)

inductive Rose (α : Type) where
  | node (v : α) (kids : List (Rose α))

partial def Rose.sum : Rose Nat → Nat
  | .node v kids => v + (kids.map Rose.sum).sum
partial def Rose.upper : Rose String → Rose String
  | .node v kids => .node v.toUpper (kids.map upper)

mutual
inductive Expr (α : Type) where
  | lit (a : α)
  | call (args : Array (Arg α))
  | opt (e : Option (Expr α))
  | scale (p : α × Expr α)
inductive Arg (α : Type) where
  | pos (e : Expr α)
  | named (name : String) (e : Expr α)
end

mutual
partial def Expr.eval : Expr Nat → Nat
  | .lit a => a
  | .call xs => (xs.map Arg.eval).foldl (· + ·) 0
  | .opt none => 0
  | .opt (some e) => e.eval
  | .scale (k, e) => k * e.eval
partial def Arg.eval : Arg Nat → Nat
  | .pos e => e.eval
  | .named n e => n.length + e.eval
end
def Arg.sample (s : String) : Arg String := .named s (.call #[.pos (.scale (s, .lit "x")), .pos (.opt none)])

inductive Outcome (ε α : Type) where
  | bad (error : ε)
  | good (value : α)
def half (n : Nat) : Outcome String Nat := if n % 2 == 0 then .good (n / 2) else .bad s!"{n} is odd"
def Outcome.count (o : Outcome (Tree Nat) (Option (Box Nat))) : Nat := match o with
  | .bad t => t.toList.length
  | .good b => (b.map (·.val)).getD 0

inductive Mixed (α : Type) where
  | only (n : Nat)
  | full (x : Float) (n : UInt32) (a : α)
def Mixed.next : Mixed Bool → Mixed Nat
  | .only n => .only (n + 1)
  | .full x n a => .full (x * 2) (n + 1) a.toNat

inductive Phantom (α : Type) where
  | a
  | b
def Phantom.flip : Phantom Nat → Phantom String
  | .a => .b
  | .b => .a

inductive Wrapped (α : Type) where
  | mk (a : α)
def Wrapped.show : Wrapped Nat → Wrapped String
  | .mk a => .mk (toString a)

structure Garden where
  name : String
  tree : Tree String
  beds : Tree (Array Nat)
def Garden.grow (g : Garden) : Garden := { g with tree := .node g.tree g.name .leaf }

end Generics

namespace Bytes

def of (xs : List Nat) : ByteArray := (xs.map (·.toUInt8)).toByteArray
def nats (a : ByteArray) : List Nat := a.toList.map (·.toNat)

def edit (xs : List Nat) (i b : Nat) : List Nat × List Nat × List Nat :=
  let a := of xs
  (nats ((a.set! i b.toUInt8).push 7), nats a, nats (ByteArray.mk (a.data.push 9)))
def slice (xs ys : List Nat) (srcOff destOff len : Nat) : List Nat × List Nat × List Nat :=
  let a := of xs
  let b := of ys
  (nats (a.copySlice srcOff b destOff len), nats ((a ++ b).extract srcOff len), nats b)
def order (xs ys : List Nat) : Bool × Bool × Bool × Nat × UInt64 × USize :=
  let a := of xs
  let b := of ys
  (a == b, a < b, a ≤ b, (match compare a b with | .lt => 0 | .eq => 1 | .gt => 2), hash a, a.usize)
def total (xs : List Nat) : Nat × Nat × Bool := Id.run do
  let a := of xs
  let mut sum := 0
  for b in a do sum := sum + b.toNat
  return (sum, a.foldl (fun acc b => acc * 3 + b.toNat) 1, a.isEmpty)
def text (s : String) : List Nat × Nat × String := (nats s.toUTF8, s.utf8ByteSize, String.fromUTF8! (s.toUTF8.push 33))
def decode (xs : List Nat) : Option String := String.fromUTF8? (of xs)
def byteAt (xs : List Nat) (i : Nat) : Nat := ((of xs).get! i).toNat + ((of xs)[i]?.getD 0).toNat

def join (a b : ByteArray) : ByteArray := (a ++ b).push 0
def size (a : ByteArray) : Nat := a.size
def utf8 (s : String) (extra : Option ByteArray) : ByteArray := s.toUTF8 ++ extra.getD .empty
structure Packet where
  id : Nat
  body : ByteArray
def Packet.grow (p : Packet) : Packet := { p with body := p.body.push p.id.toUInt8 }
def chunks (a : ByteArray) (n : Nat := 2) : List ByteArray := [a.extract 0 n, a.extract n a.size]

end Bytes

namespace Effects

def stSum (xs : List Nat) : Nat × List Nat := runST fun σ => do
  let sum : ST.Ref σ Nat ← ST.mkRef 0
  let seen : ST.Ref σ (Array Nat) ← ST.mkRef #[]
  for x in xs do
    sum.modify (· + x)
    let before ← seen.get
    seen.modify (·.push x)
    if before.size > 2 then seen.set (before.push 0)
  let total ← sum.get
  let all ← seen.get
  return (total, all.toList)

def hello (name : String) : IO Unit := IO.println s!"hello {name}"
def count (n : Nat) : IO Nat := do
  let mut sum := 0
  for i in [0:n] do
    IO.print s!"{i} "
    sum := sum + i
  IO.eprintln "done"
  (← IO.getStdout).flush
  return sum
def checked (n : Nat) : IO Nat := do
  if n == 0 then throw (IO.userError "zero")
  try
    if n == 1 then throw (IO.userError "one")
    pure n
  catch e => IO.println s!"caught {e}"; pure 100
def counter (n : Nat) : IO (List Nat) := do
  let r ← IO.mkRef (#[] : Array Nat)
  for i in [0:n] do r.modify (·.push i)
  let first ← r.get
  r.modify (·.push 99)
  return first.toList ++ (← r.get).toList
def elapsed : BaseIO Bool := do
  let a ← IO.monoMsNow
  let b ← IO.monoNanosNow
  return a ≤ b
def parse (s : String) : EIO String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {s}"
def echo : IO String := do
  let line ← (← IO.getStdin).getLine
  return line.trimAsciiEnd.toString.toUpper
structure Report where
  lines : Nat
  ok : Bool
def report (xs : List String) (loud : Bool := false) : IO Report := do
  for x in xs do if loud then IO.println x
  return { lines := xs.length, ok := true }
abbrev App := IO
def viaAlias (n : Nat) : App Nat := pure (n + 1)
def bytes (b : ByteArray) : IO Unit := do (← IO.getStdout).write b
structure IOError where
  code : Nat
def missing (code : Nat) : IO IOError := do
  if code == 0 then throw (IO.Error.noFileOrDirectory "f.txt" 2 "missing")
  pure ⟨code⟩

end Effects

namespace Files

def roundTrip (path text : String) : IO String := do
  IO.FS.writeFile path text
  IO.FS.readFile path
def append (path line : String) : IO (Array String) := do
  IO.FS.withFile path .append fun h => h.putStrLn line
  IO.FS.lines path
def info (path : String) : IO (Bool × Bool × Nat) := do
  let p : System.FilePath := path
  if !(← p.pathExists) then return (false, false, 0)
  return (true, ← p.isDir, (← p.metadata).byteSize.toNat)
def read (path : String) : IO String := IO.FS.readFile path
def readOr (path : String) : IO String := do
  try IO.FS.readFile path
  catch
    | .noFileOrDirectory file _ _ => pure s!"missing {file}"
    | e => throw e
def binary (path : String) (bytes : ByteArray) : IO ByteArray := do
  IO.FS.writeBinFile path bytes
  IO.FS.readBinFile path
def create (path : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .writeNew
  h.putStr "new"
def tree (dir : String) : IO (List String) := do
  let d : System.FilePath := dir
  IO.FS.createDir d
  IO.FS.writeFile (d / "b.txt") "b"
  IO.FS.writeFile (d / "a.txt") "a"
  IO.FS.rename (d / "b.txt") (d / "c.txt")
  let names := (← d.readDir).toList.map (·.fileName)
  IO.FS.removeFile (d / "a.txt")
  IO.FS.removeFile (d / "c.txt")
  IO.FS.removeDir d
  return names ++ [toString (← d.pathExists)]
def env (key : String) : IO (Option String) := IO.getEnv key
def cwd : IO String := do return (← IO.currentDir).toString
def joined (a b : String) : String := (System.FilePath.mk a / b).toString
def nap (ms : Nat) : IO Unit := IO.sleep ms.toUInt32
def misuse (path : String) : IO String := do
  let h ← IO.FS.Handle.mk path .write
  try h.getLine catch e => pure s!"caught: {e}"
def say (s : String) : IO String := do
  try IO.println s; pure "said" catch e => pure s!"caught: {e}"
def quit (code : Nat) : IO Unit := do
  try IO.Process.exit code.toUInt8 finally IO.println "finally"

end Files

def climb : Nat → Nat
  | 0 => 0
  | n + 1 => climb n + 1

namespace Linear

def twice : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: twice xs

def keep : List Nat → List Nat
  | [] => []
  | x :: xs => if x % 2 == 0 then x :: keep xs else keep xs

def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

def scan (k : Nat) : List Nat → Nat × List Nat
  | [] => (k, [])
  | x :: xs =>
    let (s, r) := scan k xs
    let t := if s % 3 == 0 then s + x else if x == 7 then k else s * 2 % 1000
    (t, t :: (if t > 9 then r else r ++ [t]))

def pick (k : Nat) : List (Nat × Nat) → List Nat
  | [] => [k]
  | (a, b) :: xs => if a < b then b :: pick a xs else a :: pick b xs

def pairUp : List Nat → List Nat
  | x :: y :: xs => if x == y then (x + y) :: pairUp xs else x :: pairUp (y :: xs)
  | xs => xs

mutual
inductive Rose where
  | node (v : Nat) (children : Roses)

inductive Roses where
  | nil
  | cons (r : Rose) (rs : Roses)
end

mutual
def Rose.sum : Rose → Nat
  | .node v rs => v + rs.sum

def Roses.sum : Roses → Nat
  | .nil => 0
  | .cons r rs => r.sum + rs.sum
end

def roseOf (leaves : Nat) : Nat → Rose
  | 0 => .node 1 .nil
  | n + 1 => .node 1 (leaves.fold (fun _ _ rs => .cons (.node 1 .nil) rs) (.cons (roseOf leaves n) .nil))

def roseSum (leaves depth : Nat) : Nat := (roseOf leaves depth).sum

def wide (k : Nat) : List Nat → Nat
  | [] => k
  | x :: xs =>
    let a0 := (x * 3 + x) % (k + 7)
    let a1 := (a0 * 4 + x) % (k + 8)
    let a2 := (a1 * 5 + x) % (k + 9)
    let a3 := (a2 * 6 + x) % (k + 10)
    let a4 := (a3 * 7 + x) % (k + 11)
    let a5 := (a4 * 8 + x) % (k + 12)
    let a6 := (a5 * 9 + x) % (k + 13)
    let a7 := (a6 * 10 + x) % (k + 14)
    let a8 := (a7 * 11 + x) % (k + 15)
    let a9 := (a8 * 12 + x) % (k + 16)
    let a10 := (a9 * 13 + x) % (k + 17)
    let a11 := (a10 * 14 + x) % (k + 18)
    let a12 := (a11 * 15 + x) % (k + 19)
    let a13 := (a12 * 16 + x) % (k + 20)
    let a14 := (a13 * 17 + x) % (k + 21)
    let a15 := (a14 * 18 + x) % (k + 22)
    let a16 := (a15 * 19 + x) % (k + 23)
    let a17 := (a16 * 20 + x) % (k + 24)
    let a18 := (a17 * 21 + x) % (k + 25)
    let a19 := (a18 * 22 + x) % (k + 26)
    let a20 := (a19 * 23 + x) % (k + 27)
    let a21 := (a20 * 24 + x) % (k + 28)
    let a22 := (a21 * 25 + x) % (k + 29)
    let a23 := (a22 * 26 + x) % (k + 30)
    let a24 := (a23 * 27 + x) % (k + 31)
    let a25 := (a24 * 28 + x) % (k + 32)
    let a26 := (a25 * 29 + x) % (k + 33)
    let a27 := (a26 * 30 + x) % (k + 34)
    let a28 := (a27 * 31 + x) % (k + 35)
    let a29 := (a28 * 32 + x) % (k + 36)
    let a30 := (a29 * 33 + x) % (k + 37)
    let a31 := (a30 * 34 + x) % (k + 38)
    let a32 := (a31 * 35 + x) % (k + 39)
    let a33 := (a32 * 36 + x) % (k + 40)
    let a34 := (a33 * 37 + x) % (k + 41)
    let a35 := (a34 * 38 + x) % (k + 42)
    let a36 := (a35 * 39 + x) % (k + 43)
    let a37 := (a36 * 40 + x) % (k + 44)
    let a38 := (a37 * 41 + x) % (k + 45)
    let a39 := (a38 * 42 + x) % (k + 46)
    wide k xs + a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23 + a24 + a25 + a26 + a27 + a28 + a29 + a30 + a31 + a32 + a33 + a34 + a35 + a36 + a37 + a38 + a39

inductive Bush where
  | mk (l : Option Bush) (v : Nat) (r : Option Bush)

def Bush.insert (x : Nat) : Bush → Bush
  | mk l v r =>
    if x < v then match l with
      | none => mk (some (mk none x none)) v r
      | some l => mk (some (l.insert x)) v r
    else match r with
      | none => mk l v (some (mk none x none))
      | some r => mk l v (some (r.insert x))

def Bush.toList : Bush → List Nat
  | mk l v r =>
    (match l with | none => [] | some l => l.toList) ++ v :: (match r with | none => [] | some r => r.toList)

def bushSort (xs : List Nat) : List Nat := (xs.foldl (fun b x => b.insert x) (Bush.mk none 5 none)).toList

def halve : List Nat → Except String (List Nat)
  | [] => pure []
  | x :: xs => do
    if x % 2 == 1 then throw s!"odd {x}"
    return x / 2 :: (← halve xs)

inductive Log where
  | done
  | note (n : Nat) (rest : Log)
  | skip (rest : Log)

-- Not a tree, though `rest` is field 1 of one constructor and field 0 of the other.
def Log.sum : Log → Nat
  | .done => 0
  | .note n r => n + r.sum
  | .skip r => r.sum + 1

def Log.ofNat : Nat → Log
  | 0 => .done
  | n + 1 => if n % 2 == 0 then .note n (ofNat n) else .skip (ofNat n)

def tally (n : Nat) : Nat := (Log.ofNat n).sum

def row : List Nat → Nat
  | [] => 0
  | x :: xs => x + row xs
def sheet : List (List Nat) → Nat
  | [] => 0
  | r :: rs => let n := sheet rs; n + row r
def book : List (List (List Nat)) → Nat
  | [] => 0
  | s :: ss => let n := book ss; n + sheet s

@[noinline] def step (n : Nat) : Nat := n + 1

open Lean in
macro "steps! " k:num t:term:max : term => k.getNat.foldM (fun _ _ acc => `(step $acc)) t

def large : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if x % 2 == 0 then let r := large xs; x + steps! 130 r
    else let y := steps! 9 x; let r := large xs; 7 * y + steps! 130 r

end Linear

def sleep (n : Nat) : Nat := n + 1
def exit (n : Nat) : Nat := n + 2
def format (n : Nat) : Nat := n + 3
def raise (n : Nat) : Nat := n

namespace Derived

structure Member where
  name : String
  age : Nat
  tags : List String
  deriving Lean.ToJson, Lean.FromJson

inductive Figure where
  | circle (r : Nat) | rect (w h : Nat) | dot
  deriving Lean.ToJson, Lean.FromJson

def member (s : String) : String :=
  match Lean.Json.parse s >>= Lean.fromJson? (α := Member) with
  | .ok m => (Lean.toJson m).compress
  | .error e => e

def figure (s : String) : String :=
  match Lean.Json.parse s >>= Lean.fromJson? (α := Figure) with
  | .ok f => (Lean.toJson f).compress
  | .error e => e

end Derived

namespace BitVecs

def arith8 (a b : BitVec 8) : List Nat :=
  [a + b, a - b, a * b, a / b, a % b, a &&& b, a ||| b, a ^^^ b, ~~~a, -a, a <<< (b.toNat % 9), a >>> (b.toNat % 9),
   a.sshiftRight (b.toNat % 9), a.rotateLeft (b.toNat % 9), a.sdiv b, a.smod b].map (·.toNat)
def facts8 (a b : BitVec 8) : List Bool := [a < b, a ≤ b, a == b, a.slt b, a.sle b, a.msb, a.getLsbD 3]
def widths (a : BitVec 8) (b : BitVec 128) : List Int :=
  [(a.zeroExtend 16).toNat, (a.signExtend 16).toNat, a.toInt, (b * b + 1).toNat, (b.truncate 8).toNat, (a ++ a).toNat, b.toInt]
def ofNats (n : Nat) (i : Int) : List Nat := [(BitVec.ofNat 8 n).toNat, (BitVec.ofInt 8 i).toNat, (BitVec.ofNat 0 n).toNat]
def bump (x : BitVec 8) (by_ : BitVec 8 := 5#8) : BitVec 8 := x + by_
def wide (x : BitVec 128) : BitVec 128 := x * 3
def empty (x : BitVec 0) : Nat := x.toNat

end BitVecs

namespace Signed

def arith8 (a b : Int) : List Int :=
  let x := a.toInt8
  let y := b.toInt8
  [x + y, x - y, x * y, x / y, x % y, -x, x.abs, x &&& y, x ||| y, x ^^^ y, ~~~x, x <<< y, x >>> y].map (·.toInt)
def facts8 (a b : Int) (f : Float) : List Bool × List Int × Float :=
  let x := a.toInt8
  let y := b.toInt8
  ([x < y, x ≤ y, x == y, x != y], [x.toInt16.toInt, x.toInt32.toInt, x.toInt64.toInt, x.toISize.toInt, (Int8.ofNat a.toNat).toInt, f.toInt8.toInt, (x == y).toInt8.toInt], x.toFloat)
def arith16 (a b : Int) : List Int :=
  let x := a.toInt16
  let y := b.toInt16
  [x + y, x - y, x * y, x / y, x % y, -x, x.abs, x &&& y, x ||| y, x ^^^ y, ~~~x, x <<< y, x >>> y].map (·.toInt)
def facts16 (a b : Int) (f : Float) : List Bool × List Int × Float :=
  let x := a.toInt16
  let y := b.toInt16
  ([x < y, x ≤ y, x == y, x != y], [x.toInt8.toInt, x.toInt32.toInt, x.toInt64.toInt, x.toISize.toInt, (Int16.ofNat a.toNat).toInt, f.toInt16.toInt, (x == y).toInt16.toInt], x.toFloat)
def arith32 (a b : Int) : List Int :=
  let x := a.toInt32
  let y := b.toInt32
  [x + y, x - y, x * y, x / y, x % y, -x, x.abs, x &&& y, x ||| y, x ^^^ y, ~~~x, x <<< y, x >>> y].map (·.toInt)
def facts32 (a b : Int) (f : Float) : List Bool × List Int × Float :=
  let x := a.toInt32
  let y := b.toInt32
  ([x < y, x ≤ y, x == y, x != y], [x.toInt8.toInt, x.toInt16.toInt, x.toInt64.toInt, x.toISize.toInt, (Int32.ofNat a.toNat).toInt, f.toInt32.toInt, (x == y).toInt32.toInt], x.toFloat)
def arith64 (a b : Int) : List Int :=
  let x := a.toInt64
  let y := b.toInt64
  [x + y, x - y, x * y, x / y, x % y, -x, x.abs, x &&& y, x ||| y, x ^^^ y, ~~~x, x <<< y, x >>> y].map (·.toInt)
def facts64 (a b : Int) (f : Float) : List Bool × List Int × Float :=
  let x := a.toInt64
  let y := b.toInt64
  ([x < y, x ≤ y, x == y, x != y], [x.toInt8.toInt, x.toInt16.toInt, x.toInt32.toInt, x.toISize.toInt, (Int64.ofNat a.toNat).toInt, f.toInt64.toInt, (x == y).toInt64.toInt], x.toFloat)
def arithSize (a b : Int) : List Int :=
  let x := a.toISize
  let y := b.toISize
  [x + y, x - y, x * y, x / y, x % y, -x, x.abs, x &&& y, x ||| y, x ^^^ y, ~~~x, x <<< y, x >>> y].map (·.toInt)
def factsSize (a b : Int) (f : Float) : List Bool × List Int × Float :=
  let x := a.toISize
  let y := b.toISize
  ([x < y, x ≤ y, x == y, x != y], [x.toInt8.toInt, x.toInt16.toInt, x.toInt32.toInt, x.toInt64.toInt, (ISize.ofNat a.toNat).toInt, f.toISize.toInt, (x == y).toISize.toInt], x.toFloat)

structure Delta where
  dx : Int8
  dy : Int64
def Delta.flip (d : Delta) : Delta := ⟨-d.dx, -d.dy⟩
def clamp (xs : List Int16) (lo : Int16 := -5) : List Int16 := xs.map (max lo)
def widen (a : Int8) (b : ISize) : Int32 × Option Int64 := (a.toInt32 * 1000, if b < 0 then none else some b.toInt64)

end Signed

namespace Tasks

def parSum (xs : List Nat) : Nat :=
  let ts := xs.map fun x => Task.spawn fun _ => x * x
  ts.foldl (fun acc t => acc + t.get) 0
def chain (n : Nat) : Nat :=
  let t := (Task.spawn fun _ => n + 1).map (· * 2)
  (t.bind fun v => Task.spawn fun _ => v + 3).get
def shared (xs : Array Nat) : Array Nat :=
  let t := Task.pure xs
  (t.get.push 1) ++ t.get
def jobs (n : Nat) : IO (List Nat) := do
  let ts ← (List.range n).mapM fun i => IO.asTask (do IO.println s!"job {i}"; return i * 10)
  ts.mapM fun t => do IO.ofExcept (← IO.wait t)
def failing : IO String := do
  let t ← IO.asTask (throw (IO.userError "boom") : IO Nat)
  match t.get with
  | .ok v => return s!"ok {v}"
  | .error e => return s!"error {e}"
def mapped (n : Nat) : IO Nat := do
  let t ← IO.asTask (pure n)
  let u ← IO.mapTask (fun r => return r.toOption.getD 0 + 1) t
  let w ← IO.bindTask u fun v => IO.asTask (pure (v.toOption.getD 0 * 2))
  IO.cancel w
  let any ← IO.waitAny [w, u]
  let all ← IO.mapTasks (fun vs => pure vs.length) [t, u]
  return any.toOption.getD 0 + all.get.toOption.getD 0 + (if ← IO.checkCanceled then 1000 else 0)

end Tasks

namespace Hashes

structure Pt where
  x : Nat
  y : Nat
  deriving BEq, Hashable

structure Inv where
  stock : Std.HashMap String Nat
  name : String

structure Shadow where
  h : Std.HashMap String Nat
  m : Std.HashMap String Nat
  c : Std.HashSet String

def Shadow.size (x : Shadow) : Nat := x.h.size + x.m.size + x.c.size

structure Blank where
  id : Nat
  tags : Std.HashSet String := {}
  stock : Std.HashMap String Nat := {}
  order : Std.TreeMap Nat String := ∅
  filled : Std.HashSet Nat := .ofList [1]

def spread (m : Std.HashMap Nat Nat := .emptyWithCapacity 1000) (s : Std.HashSet Nat := .emptyWithCapacity 1000) : List Nat :=
  ((List.range 20).foldl (fun m i => m.insert (i * 37) i) m).keys ++ s.toList

def Blank.size (x : Blank) (extra : Std.HashMap Nat Nat := {}) (more : Std.HashSet Nat := ∅) : Nat :=
  x.tags.size + x.stock.size + x.order.size + x.filled.size + extra.size + more.size

def count (ws : List String) : Std.HashMap String Nat := ws.foldl (fun m w => m.insert w (m.getD w 0 + 1)) {}
def total (m : Std.HashMap String Nat) : Nat := m.fold (fun n _ v => n + v) 0
def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat := m.insert k (m.getD k 0 + 1)
def shrink (m : Std.HashMap Nat Nat) (n : Nat) : Std.HashMap Nat Nat := (List.range n).foldl (·.erase ·) m
def order (m : Std.HashMap Nat Nat) : List Nat := m.fold (fun ks k _ => k :: ks) []
def names (m : Std.HashMap Nat String) : List String := m.fold (fun ns _ n => n :: ns) []
def sorted (m : Std.TreeMap Int (List String)) : Std.TreeMap Int (List String) := m.insert 0 ["zero"]
def grid (ps : List Pt) : Std.HashMap Pt Bool := ps.foldl (fun m p => m.insert p (p.x == p.y)) {}
def nested (m : Std.HashMap String (Std.HashMap Nat String)) : Option (Std.HashMap Nat String) := m.get? "a"
def Inv.add (i : Inv) (k : String) : Inv := { i with stock := i.stock.insert k 1 }

-- Not the instances of `Nat`: keys that are equal modulo 10 are one key.
def lastBEq : BEq Nat := ⟨fun a b => a % 10 == b % 10⟩
def lastHash : Hashable Nat := ⟨fun a => hash (a % 10)⟩
def byLast (m : @Std.HashMap Nat String lastBEq lastHash) (k : Nat) : Option String := @Std.HashMap.get? Nat String lastBEq lastHash m k

def eighthHash : Hashable Nat := ⟨fun a => hash (a / 8)⟩
def eighths (m : @Std.HashMap Nat Nat instBEqOfDecidableEq eighthHash) : List Nat := m.fold (fun ks k _ => k :: ks) []
def sized (xs : Array Nat) (m : Std.HashMap Nat Nat) : Array Nat := xs.push m.size
def totalPlus (m : Std.HashMap Nat Nat) (a : Nat) : Nat := m.fold (fun n _ v => n + v) a

def neverBEq : BEq Nat := ⟨fun _ _ => false⟩
def neverTotal (m : @Std.HashMap Nat Nat neverBEq inferInstance) : Nat := m.fold (fun n _ v => n + v) 0
def charTotal (m : Std.HashMap Char Nat) : Nat := m.fold (fun n _ v => n + v) 0
def maybeTotal (m : Std.HashMap (Option String) Nat) : Nat := m.fold (fun n _ v => n + v) 0
def bytesTotal (m : Std.TreeMap ByteArray Nat fun a b => compare a.toList b.toList) : Nat := m.foldl (fun n _ v => n + v) 0

structure Item where
  price : Float
  tags : List String
  deriving BEq

def restock (m : Std.HashMap Nat Item) (k : Nat) (t : String) : Std.HashMap Nat Item := m.modify k fun i => { i with tags := t :: i.tags }
def discard (m : Std.HashMap Nat Item) (n : Nat) : Std.HashMap Nat Item := (List.range n).foldl (·.erase ·) m
def tags (m : Std.HashMap Nat Item) : List String := m.fold (fun ts _ i => i.tags ++ ts) []
def negative (m : Std.HashMap Nat Item) : Nat := m.fold (fun n _ i => if (1 / i.price) < 0 then n + 1 else n) 0
def held (m : Std.TreeMap String (Option Item)) : Nat := m.foldl (fun n _ i => if i.isSome then n + 1 else n) 0

structure Index (α : Type) where
  entries : Std.HashMap String α

def lookup (i : Index Nat) (k : String) : Nat := i.entries.getD k 0

def bitsCmp (a b : Float) : Ordering := compare a.toBits b.toBits
def lastDigit (a b : Nat) : Ordering := compare (a % 10) (b % 10)
def digits (m : Std.TreeMap Nat String lastDigit) : Nat := m.size

def zeros (n : Nat) : Std.TreeMap Float Nat bitsCmp := (({} : Std.TreeMap Float Nat bitsCmp).insert 0.0 n).insert (-0.0) (n + 1)
def signs (m : Std.TreeMap Float Nat bitsCmp) : Nat := m.size

end Hashes

namespace Sets

structure Tags where
  names : Std.HashSet String

def size (s : Std.HashSet Nat) : Nat := s.size
def add (s : Std.HashSet String) (x : String) : Std.HashSet String := s.insert x
def ofList (xs : List Int) : Std.HashSet Int := Std.HashSet.ofList xs
def same (s : Std.HashSet Int) : Std.HashSet Int := s
def shrink (s : Std.HashSet Int) (n : Nat) : Std.HashSet Int := (List.range n).foldl (fun s k => s.erase (Int.ofNat k)) s
def order (s : Std.HashSet Int) : List Int := s.fold (fun ks k => k :: ks) []
def eighths (s : @Std.HashSet Nat instBEqOfDecidableEq Hashes.eighthHash) (a : Nat) : List Nat := s.fold (fun ks k => k :: ks) [a]
def has (s : Option (Std.HashSet Nat)) (k : Nat) : Bool := s.any (·.contains k)
def Tags.count (t : Tags) : Nat := t.names.size
def nested (ss : List (Std.HashSet Nat)) : Nat := ss.foldl (· + ·.size) 0

structure Labels where
  names : Std.TreeSet String := {}
def Labels.join (a b : Labels) : Labels := ⟨a.names ∪ b.names⟩
def sorted (s : Std.TreeSet Int) (extra : Std.TreeSet Int := {}) : Std.TreeSet Int := s ∪ extra
def listed (s : Std.TreeSet Int) : List Int := s.toList
def longest (s : Std.TreeSet String (fun a b => compare b.length a.length)) : Option String := s.min?

end Sets

namespace Unsupported

def size (xs : Array Float) : Nat := (ShareCommon.shareCommon' xs).size
def add' (a b : Nat) : Nat := a + b
def «quote"d#{x}» (f : Nat → Nat) : Nat := f 1
structure Holder where
  f : Nat → Nat
def held (h : Holder) : Nat := h.f 1
def counter (n : Nat) : StateM Nat Unit := set n
def same [BEq Nat] (a : Nat) : Bool := a == a
def flag (n : Nat) : Option Unit := if n > 0 then some () else none
def results (xs : List (Except String Nat)) : Nat := xs.length
def badPart (x : Sum Primed Nat) : Nat := match x with | .inl _ => 0 | .inr n => n
def imported (x : Lean.Json) : Nat := if x.isNull then 0 else 1
private structure Secret where
  n : Nat
def secretly (x : Secret) : Nat := x.n
structure Forest where
  trees : List Forest
def forestSize (f : Forest) : Nat := f.trees.length
inductive Tree (α : Type) where
  | leaf (n : { n : Nat // 0 < n })
  | node (l : Tree α) (v : Nat → α)
def trees (ts : List (Tree Nat)) : Nat := ts.length
inductive Proof (α : Type) where
  | mk (n : Nat) (a : α) (h : 0 < n)
def proof (p : Proof Nat) : Nat := match p with | .mk n _ _ => n
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (rest : Vec α n) : Vec α (n + 1)
def vec (_ : Vec Nat 2) : Nat := 2
structure Node (α : Type) where
  v : α
  kids : List (Node α)
def node (n : Node Nat) : Nat := n.v
structure Both (α β : Type) where
  pair : α × β
def both (b : Both Nat (Nat × Nat)) : Nat := b.pair.1
structure Boxed (α : Type) where
  box : Generics.Box (Nat × α)
def boxed (b : Boxed (Nat × Nat)) : Nat := b.box.val.1
structure Bounded (α : Type) where
  value : α
  n : Nat
  i : Fin n
def bounded (b : Bounded (Nat × Nat)) : Nat := b.n
inductive Token (n : Nat) where
  | mk
def token (t : Token 3) : Nat := match t with | .mk => 3
abbrev MaybeNat := Option Nat
def maybeTwice (x : Option MaybeNat) : Nat := (x.getD none).getD 0
def actions (xs : List (IO Nat)) : Nat := xs.length

end Unsupported

namespace Init

initialize counter : Nat ← pure 5
def useCounter (n : Nat) : Nat := counter + n
initialize table : Array Nat ← pure ((List.range 5).toArray.map (· * 2))
initialize hits : IO.Ref Nat ← IO.mkRef 0
def bump : IO Nat := do hits.modify (· + 1); return (← hits.get) + table.size
initialize mode : String ← do
  if (← IO.getEnv "LYDITE_FIXTURE_FAIL").isSome then throw (IO.userError "no config")
  return "ok"
def useMode (n : Nat) : String := s!"{mode}{n}"
initialize runs : IO.Ref Nat ← IO.mkRef 0
initialize slow : Nat ← do IO.sleep 50; runs.modify (· + 1); runs.get
def useSlow (n : Nat) : Nat := slow + n
-- Not a literal array: the clock read keeps the compiler from folding it. Not a short fold: it must outlast Ruby's 100 ms thread slice.
initialize lazyArr : Thunk (Array Nat) ← do
  let n ← IO.monoMsNow
  let a := Array.range (if n == 0 then 6 else 5)
  pure (Thunk.mk fun _ => let b := a.push 1; b.push ((List.range 1000000).foldl (· + ·) 0 % 7))
def forced (_ : Unit) : Array Nat := lazyArr.get
initialize brittleArr : Thunk (Array Nat) ← do
  let n ← IO.monoMsNow
  let a := Array.range (if n == 0 then 6 else 5)
  pure (Thunk.mk fun _ => let b := a.push 1; b.push ((List.range 1000001).foldl (· + ·) 0 % 7))
def brittle (_ : Unit) : Array Nat := brittleArr.get
initialize off : Bool ← do runs.modify (· + 10); return false
def useOff (n : Nat) : Bool × Nat := (off, n)
def runCount : IO Nat := runs.get
def roll (lo hi : Nat) : IO Nat := IO.rand lo hi
def seeded (seed n : Nat) : List Nat := Id.run do
  let mut g := mkStdGen seed
  let mut out := []
  for _ in [0:n] do
    let (x, g') := randNat g 0 100
    g := g'
    out := x :: out
  return out

end Init

structure Encoding where
  bits : Nat

structure Process where
  pid : Nat
  name : String

structure Data where
  bytes : ByteArray

inductive Math where
  | add (a b : Nat)
  | neg (a : Int)

structure ArgumentError where
  code : Nat

structure IndexError where
  pos : Nat

structure Struct where
  ok : Bool

def shadowed (e : Encoding) (p : Process) (d : Data) (m : Math) (a : ArgumentError) (i : IndexError) (s : Struct) : String × Nat :=
  (p.name ++ "!", e.bits + p.pid + d.bytes.size + a.code + i.pos + (if s.ok then 1 else 0) + match m with | .add a b => a + b | .neg _ => 0)

structure Rational where
  whole : Nat

def rationalAdd (r : Rational) (q : Rat) : Rational × Rat := (⟨r.whole + 1⟩, q + r.whole)

namespace Ratios

def arith (a b : Rat) : List Rat := [a + b, a - b, a * b, a / b, -a, a⁻¹, a ^ 3, a ^ (-2 : Int), a.abs, min a b, max a b]
def compare (a b : Rat) : Bool × Bool × Bool := (a < b, a ≤ b, a == b)
def parts (a : Rat) : Int × Nat × Int × Int := (a.num, a.den, a.floor, a.ceil)
def text (a : Rat) : String := s!"{a} {repr a}"
def reduced (n : Int) (d : Nat) : Rat := mkRat n d
def tax (yen : Nat) (rate : Rat := 0.1) : Nat := ((yen : Rat) * (1 + rate)).floor.toNat
def shift (a : Rat := 3) (b : Rat := -1 / 2) : Rat := a + b
def huge (a : Nat) (b : Rat := 1e1000000000) : Bool := (a : Rat) < b
def slowRate : Nat → Nat → Nat
  | 0, k => k % 5
  | n + 1, k => (slowRate n (2 * k) + slowRate n (2 * k + 1)) % 1000003
def slow (a : Rat := slowRate 22 1) : Rat := a
def positive (a : { r : Rat // 0 < r }) : Rat := a.1
def twice (a : Option Rat) : Option Rat := a.map (2 * ·)
def total (xs : List Rat) : Rat := xs.foldl (· + ·) 0
def tally (xs : List Rat) : Std.HashMap Rat Nat := xs.foldl (fun m x => m.alter x fun c => some (c.getD 0 + 1)) {}

structure Item where
  price : Nat
  rate : Rat := 1 / 10

def Item.total (i : Item) : Rat := i.price * (1 + i.rate)

end Ratios

namespace Dates
open Std.Time

structure Plan where
  name : String
  startedOn : PlainDate
  canceledOn : Option PlainDate := none

def Plan.renew (p : Plan) (months : Int) : Plan := { p with startedOn := p.startedOn.addMonthsClip (.ofInt months) }
def Plan.same (p : Plan) : Plan := p
def shift (d : PlainDate) (days : Int) : PlainDate := d.addDays (.ofInt days)
def between (a b : PlainDate) : Int := (b.toEpochDay - a.toEpochDay).toInt
def facts (d : PlainDate) : String × Int × Int × Int := (toString d, d.weekday.toOrdinal.val, d.dayOfYear.val, d.toEpochDay.val)
def onDay (n : Int) : String × Int × Int × Int := facts (.ofEpochDay (.ofInt n))
def parse (s : String) : Except String PlainDate := PlainDate.fromSQLDateString s
def latest (ds : List PlainDate) : Option PlainDate :=
  ds.foldl (fun m d => if m.any (compare · d |>.isGE) then m else some d) none
def tally (ds : Array PlainDate) : Std.TreeMap PlainDate Nat := ds.foldl (fun m d => m.alter d fun c => some (c.getD 0 + 1)) {}
def weekday (d : { d : PlainDate // d.weekday ≠ .sunday }) : PlainDate := d.1

structure Session where
  user : Nat
  seenAt : Timestamp

def Session.expired (s : Session) (now : Timestamp) (ttl : Nat) : Bool := s.seenAt.addSeconds (.ofNat ttl) < now
def Session.touch (s : Session) (now : Timestamp) : Session := { s with seenAt := now }
def nanos (t : Timestamp) : Int := t.toNanosecondsSinceUnixEpoch.val
def ofNanos (n : Int) : Timestamp := .ofNanosecondsSinceUnixEpoch (.ofInt n)
def clock (n : Int) : String × Int × String := (toString (ofNanos n), nanos (ofNanos n), repr (ofNanos n) |>.pretty)
def now : IO Timestamp := Timestamp.now
def day (t : Timestamp) : PlainDate := .ofEpochDay t.toDaysSinceUnixEpoch

end Dates

namespace Coverage

def u8 (a b : Nat) (f : Float) : List Nat × Float × Float :=
  let x := a.toUInt8
  let y := b.toUInt8
  ([(x / y).toNat, (x % y).toNat, (-x).toNat, (x &&& y).toNat, (x ||| y).toNat, (x ^^^ y).toNat, (~~~x).toNat,
    (x <<< y).toNat, (x >>> y).toNat, x.log2.toNat, (decide (x < y)).toNat, (decide (x ≤ y)).toNat, (decide (x = y)).toNat,
    x.toUInt16.toNat, x.toUInt32.toNat, x.toUInt64.toNat, x.toUSize.toNat, (decide (x < y)).toUInt8.toNat, (UInt8.ofBitVec x.toBitVec).toNat, f.toUInt8.toNat],
   x.toFloat, (x * y).toFloat)
def u16 (a b : Nat) (f : Float) : List Nat × Float × Float :=
  let x := a.toUInt16
  let y := b.toUInt16
  ([(x / y).toNat, (x % y).toNat, (-x).toNat, (x &&& y).toNat, (x ||| y).toNat, (x ^^^ y).toNat, (~~~x).toNat,
    (x <<< y).toNat, (x >>> y).toNat, x.log2.toNat, (decide (x < y)).toNat, (decide (x ≤ y)).toNat, (decide (x = y)).toNat,
    x.toUInt8.toNat, x.toUInt32.toNat, x.toUInt64.toNat, x.toUSize.toNat, (decide (x < y)).toUInt16.toNat, (UInt16.ofBitVec x.toBitVec).toNat, f.toUInt16.toNat],
   x.toFloat, (x * y).toFloat)
def u32 (a b : Nat) (f : Float) : List Nat × Float × Float :=
  let x := a.toUInt32
  let y := b.toUInt32
  ([(x / y).toNat, (x % y).toNat, (-x).toNat, (x &&& y).toNat, (x ||| y).toNat, (x ^^^ y).toNat, (~~~x).toNat,
    (x <<< y).toNat, (x >>> y).toNat, x.log2.toNat, (decide (x < y)).toNat, (decide (x ≤ y)).toNat, (decide (x = y)).toNat,
    x.toUInt8.toNat, x.toUInt16.toNat, x.toUInt64.toNat, x.toUSize.toNat, (decide (x < y)).toUInt32.toNat, (UInt32.ofBitVec x.toBitVec).toNat, f.toUInt32.toNat],
   x.toFloat, (x * y).toFloat)
def u64 (a b : Nat) (f : Float) : List Nat × Float × Float :=
  let x := a.toUInt64
  let y := b.toUInt64
  ([(x / y).toNat, (x % y).toNat, (-x).toNat, (x &&& y).toNat, (x ||| y).toNat, (x ^^^ y).toNat, (~~~x).toNat,
    (x <<< y).toNat, (x >>> y).toNat, x.log2.toNat, (decide (x < y)).toNat, (decide (x ≤ y)).toNat, (decide (x = y)).toNat,
    x.toUInt8.toNat, x.toUInt16.toNat, x.toUInt32.toNat, x.toUSize.toNat, (decide (x < y)).toUInt64.toNat, (UInt64.ofBitVec x.toBitVec).toNat, f.toUInt64.toNat],
   x.toFloat, (x * y).toFloat)
def usize (a b : Nat) (f : Float) : List Nat × Float × Float :=
  let x := a.toUSize
  let y := b.toUSize
  ([(x / y).toNat, (x % y).toNat, (-x).toNat, (x &&& y).toNat, (x ||| y).toNat, (x ^^^ y).toNat, (~~~x).toNat,
    (x <<< y).toNat, (x >>> y).toNat, x.log2.toNat, (decide (x < y)).toNat, (decide (x ≤ y)).toNat, (decide (x = y)).toNat,
    x.toUInt8.toNat, x.toUInt16.toNat, x.toUInt32.toNat, x.toUInt64.toNat, (decide (x < y)).toUSize.toNat, (USize.ofBitVec x.toBitVec).toNat, f.toUSize.toNat],
   x.toFloat, (x * y).toFloat)
def ints (a b : Int) : List Int × Bool :=
  ([Int.divExact (a * b) b (Int.dvd_mul_left a b), Int.divExact 0 b (Int.dvd_zero b)], (Int.decNonneg a).decide)
def bytes (xs : List Nat) (i b : Nat) : List Nat :=
  let bs := ByteArray.mk (xs.map (·.toUInt8)).toArray
  let s := if h : i < bs.size then bs.set i b.toUInt8 h else bs
  let u := if h : i.toUSize.toNat < bs.size then bs.uset i.toUSize (b + 1).toUInt8 h else bs
  (s.markLinear.toList ++ (bs.propagateMark u).toList).map (·.toNat)
def floats (xs : List Float) (i : Nat) (x : Float) : List Float :=
  let fs := FloatArray.mk xs.toArray
  let got := if h : i < fs.size then [fs.get i h] else []
  let s := if h : i < fs.size then fs.set i x h else fs
  let u := if h : i.toUSize.toNat < fs.size then fs.uset i.toUSize (x * 2) h else fs
  got ++ s.markLinear.toList ++ u.toList
def strings (s : String) (i : Nat) : List Nat × String :=
  let byte := if h : i.toUSize.toNat < s.utf8ByteSize then [(String.Internal.ugetUTF8Byte s i.toUSize h).toNat] else []
  (byte, s.propagateMark (s ++ "!"))
def refs (n : Nat) : Bool × Bool × Nat := runST fun σ => do
  let r : ST.Ref σ Nat ← ST.mkRef n
  let s : ST.Ref σ Nat ← ST.mkRef n
  r.set (n + 1)
  return (← r.ptrEq r, ← r.ptrEq s, ← r.get)
def traced (n : Nat) : Nat := dbgTraceIfShared "shared" (dbgTrace s!"n = {n}" fun _ => n + 1)
def tasks (n : Nat) : BaseIO (Nat × String) := do
  let t := Task.pure n
  return (t.get, toString (repr (← IO.getTaskState t)))
def platform : List Bool := [System.Platform.isWindows, System.Platform.isOSX, System.Platform.isLinux, System.Platform.isEmscripten]
def handles (path : String) : IO (String × Bool) := do
  let h ← IO.FS.Handle.mk path .readWrite
  h.putStr "hello world"
  h.flush
  h.rewind
  h.truncate
  h.putStr "bye"
  h.flush
  return (← IO.FS.readFile path, ← h.isTty)
def paths (path : String) : IO (String × Bool × Bool) := do
  let real ← IO.FS.realPath path
  let info ← System.FilePath.symlinkMetadata path
  return (real.toString, info.type == .file, (← IO.appPath).toString.length > 0)
def pid : IO Bool := do return (← IO.Process.getPID) > 0
def names (a b : String) (n : Nat) : List Bool :=
  let x := (Lean.Name.mkSimple a).str b |>.num n
  let y := (Lean.Name.mkSimple a).str b |>.num 1
  [x == y, x == x.getPrefix.num n, x.getPrefix == y.getPrefix, (Lean.Name.mkSimple a) == (Lean.Name.mkSimple b)]
@[noinline] def callWith (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b
def twoCaptured (x y : Nat) (xs : List Nat) : Nat :=
  let f := fun a b => a * x + b * y
  xs.foldl (fun acc a => callWith f acc a + callWith f a acc) 0
def streams : IO (Bool × String) := do
  return (← (← IO.getStdout).isTty, String.fromUTF8! (← (← IO.getStdin).read 3))
def notEmpty (dir : String) : IO Unit := do
  IO.FS.writeFile (System.FilePath.mk dir / "x") ""
  IO.FS.removeDir dir

end Coverage

namespace Lib

def nats (a b k : Nat) : List Nat × String :=
  ([a + b, a - b, a * b, a / b, a % b, a.gcd b, a.lcm b, a.log2, a <<< k, a >>> k, a &&& b, a ||| b, a ^^^ b,
    a ^ (k % 8), a.sqrt, (decide (a < b)).toNat, (decide (a ≤ b)).toNat, (compare a b).swap.isLE.toNat, a.testBit k |>.toNat,
    a.min b, a.max b, a.pred, (Nat.toDigits (k % 35 + 2) a).length],
   toString a ++ " " ++ String.ofList (Nat.toDigits (k % 35 + 2) b))
def ints (a b : Int) (k : Nat) : List Int × String :=
  ([a + b, a - b, a * b, a / b, a % b, a.tdiv b, a.tmod b, a.fdiv b, a.fmod b, a.emod b, a.ediv b, a.bmod (k + 1),
    a.bdiv (k + 1), a.natAbs, a.toNat, -a, a >>> k, a.sign, Int.gcd a b, a ^ (k % 6), a.lcm b, (compare a b).swap.isLE.toNat,
    (decide (a < b)).toNat, (decide (a ≤ b)).toNat, min a b, max a b],
   toString a ++ " " ++ toString b)
def strings (s t : String) (k : Nat) : List String × List Nat × List Bool × Option Nat × Option Int :=
  ([s.toUpper, s.toLower, s.capitalize, s.decapitalize, s.trimAscii.toString, (s.drop k).toString, (s.take k).toString,
    (s.dropEnd k).toString, (s.takeEnd k).toString, s.replace t "<>", "|".intercalate (s.splitOn t), s.pushn '語' (k % 3),
    String.ofList s.toList.reverse, s.map Char.toUpper, (s.dropWhile Char.isAlpha).toString, (s.takeWhile Char.isAlpha).toString,
    "|".intercalate ((s.split (· == ' ')).toList.map (·.toString)),
    "|".intercalate ((s.split t).toList.map (·.toString)), s ++ t, s.quote],
   [s.length, s.utf8ByteSize, (hash s).toNat, s.toList.length, (s.toList.filter Char.isDigit).length],
   [s.startsWith t, s.endsWith t, s.contains 'a', decide (s < t), s == t, s.isNat, s.isInt, s.any Char.isDigit,
    s.all Char.isAlpha, (s.splitOn t).length > 1, s.isEmpty],
   s.toNat?, s.toInt?)
def chars (c : Char) : List Bool × List Nat :=
  ([c.isAlpha, c.isDigit, c.isUpper, c.isLower, c.isWhitespace, c.isAlphanum],
   [c.toUpper.toNat, c.toLower.toNat, c.toNat, c.utf8Size])
def lists (xs ys : List Nat) (k : Nat) : List (List Nat) × List Nat × Option Nat :=
  ([xs.mergeSort, xs.reverse, xs.eraseDups, xs.filter (· % 2 == 0), (xs.partition (· < k)).1, (xs.partition (· < k)).2,
    xs.take k, xs.drop k, (xs.zip ys).map (fun (a, b) => a * 100 + b), xs.intersperse 0, (xs.span (· < k)).1,
    xs ++ ys, xs.erase k, xs.insert k, xs.rotateLeft k, (xs.splitBy (· ≤ ·)).map List.sum, xs.replace k 99,
    xs.zipWith (· + ·) ys, xs.filterMap (fun x => if x > k then some (x - k) else none), List.range (k % 10)],
   [xs.sum, xs.length, xs.foldr (fun x acc => acc * 3 + x) 0, (xs.idxOf k), xs.count k],
   (xs.zip ys).lookup k)
def arrays (xs : Array Nat) (k : Nat) : List (Array Nat) × Option Nat :=
  let sorted := xs.qsort (· < ·)
  let ys := xs.push k
  let zs := xs.setIfInBounds 0 k
  ([xs, ys, zs, sorted, xs.insertionSort (· > ·), xs.reverse, xs.extract k (k + 3), xs.eraseIdxIfInBounds k,
    ys.pop, xs.swapIfInBounds 0 k, xs.zipWith (· + ·) xs.reverse, xs.filterMap (fun x => if x % 3 == 0 then some x else none),
    xs.map (· * 2), (xs.modify k (· + 7)), Array.range (k % 10), xs.reverse.reverse.push 1],
   sorted.binSearch k (· < ·))
def owned (xs : Array String) (k : Nat) : List (Array String) × Array (Array Nat) :=
  let a := xs.push "x"
  let b := xs.modify k (· ++ "!")
  let c := a.setIfInBounds 0 "y"
  let grid := Array.replicate 3 (xs.map (·.length))
  ([xs, a, b, c, xs.reverse, b.qsort (· < ·)], (grid.modify 1 (·.push k)).modify 0 (·.setIfInBounds 0 k))
def maps (pairs : List (Nat × Nat)) (ks : List Nat) : List (Nat × Nat) × List (Option Nat) × Nat × List Nat :=
  let m := Std.HashMap.ofList pairs
  let m2 := ks.foldl (fun m k => (m.insert k (k * 2)).erase (k + 1)) m
  let s := Std.HashSet.ofList (ks ++ pairs.map (·.1))
  (m2.toList, ks.map m.get?, m2.size, s.toList)
def strMaps (pairs : List (String × Nat)) (ks : List String) : List (String × Nat) × List Bool :=
  let m := Std.HashMap.ofList pairs
  ((ks.foldl (fun m k => m.insert k k.length) m).toList, ks.map m.contains)
def floats (a b : Float) : List Float × List String × List Nat :=
  ([a + b, a - b, a * b, a / b, a.sqrt, a.floor, a.ceil, a.round, a.abs, -a, a.exp, a.log, Float.ofNat a.toUInt64.toNat,
    a.toUInt8.toFloat, Float.ofScientific a.toUInt16.toNat true 3, min a b, max a b],
   [toString a, toString (a * b), toString (a / 7)],
   [a.toUInt64.toNat, a.toUInt8.toNat, a.toUSize.toNat, (decide (a < b)).toNat, (a == b).toNat, a.isNaN.toNat])

end Lib

namespace Params

def price (arg2 userId user_id : Nat) : Nat := arg2 * 100 + userId * 10 + user_id
def kinds («class» class_ class_1 : Nat) : Nat := «class» * 100 + class_ * 10 + class_1
def numbered (_1 _1_ _9 _10 : Nat) : Nat := _1 * 1000 + _1_ * 100 + _9 * 10 + _10

end Params

namespace Imports

def add (a b : Shared.Money) : Shared.Money := ⟨a.cents + b.cents⟩
def name (t : Shared.Tag) : String := match t with | .label s => s | .blank => ""
def tags (xs : List String) : List Shared.Tag := xs.map fun s => if s.isEmpty then .blank else .label s
def step (p : Shared.Pos) : Shared.Pos := ⟨p.n + 1, by have := p.pos; omega⟩

end Imports

namespace Slices

def trimmed (s : String) : String.Slice := s.trimAscii
def size (s : String.Slice) : Nat := s.copy.length
def dropTwo (s : String.Slice) : String.Slice := s.drop 2
def afterPrefix (s : String.Slice) (p : String) : Option String.Slice := s.dropPrefix? p
def parts (s : String) : List String.Slice := (s.split ' ').toList

end Slices

namespace Clash
inductive Item where
  | one (n : Nat)
  | two (s : String)
def both (x : _root_.Clash.Item) (y : Item) : Nat := match y with | .one n => x.n + n | .two _ => x.n
end Clash

structure Wallet where
  coins : Nat
structure Wallet.Billing.Invoice where
  due : Nat
def settle (w : Wallet) (i : Wallet.Billing.Invoice) : Nat := w.coins - i.due

namespace Docs

/-- A point on the map. -/
structure Point where
  /-- Metres to the east. -/
  east : Int
  north : Int

/-- A point with a name. -/
structure Place extends Point where
  /-- Shown to
  the visitor. -/
  name : String

/-- How to get there.
shareable_constant_value: literal -/
inductive Route where
  /-- Along a straight line. -/
  | direct (to : Point)
  | none

/-- A value and its unit. -/
structure Measure (α : Type) where
  /-- The number itself. -/
  value : α
  unit : String

/-- The distance along streets.

    # not Ruby's `end`: #{raise} -/
def distance (a b : Point) : Nat := (a.east - b.east).natAbs + (a.north - b.north).natAbs

/---/
def goal (r : Route) (start : Place) : Point := match r with | .direct p => p | .none => start.toPoint
def metres (n : Nat) : Measure Nat := ⟨n, "m"⟩
def label (m : Measure String) : String := m.value ++ m.unit

end Docs

def pay (r : Receipt) (s : Ledger.Status) : Receipt × Ledger.Status :=
  match s with
  | .draft => ({ r with note := r.note ++ " paid" }, .paid)
  | .paid => (r, .paid)

namespace Kept

structure Entry where
  name : String
  count : Nat
  level : UInt8

structure Sheet where
  title : String
  entries : List Entry

def Sheet.bump (s : Sheet) (i : Nat) : Sheet :=
  { s with entries := s.entries.map fun e =>
      if e.count == i then { e with level := e.level + 1 } else e }

def Sheet.same (s : Sheet) : Sheet := s

def Entry.stamp (e : Entry) (n : Nat) : Entry :=
  (List.range n).foldl (fun e i => { e with count := e.count + 1, level := e.level + 1, name := e.name ++ toString (i % 10) }) e

structure Reading where
  level : Float32

structure Rough where
  id : Nat
  reading : Reading
  limit : Float32

structure Log where
  id : Nat
  last : Rough

def Log.same (l : Log) : Log := l

structure Rows where
  title : String
  rows : Array Nat

def Rows.add (r : Rows) (n : Nat) : Rows := { r with rows := r.rows.push n }

structure Stock where
  id : Nat
  counts : Std.HashMap String Nat

def Stock.same (s : Stock) : Stock := s

inductive Plan where
  | step (name : String) (rest : Plan)
  | both (a b : Plan)
  | done (n : Nat) (last : Bool)

def Plan.finish : Plan → Plan
  | .step n p => .step n p.finish
  | .both a b => .both a b.finish
  | .done n _ => .done n true

-- Not a constructor in Lean: a structure with one field besides proofs is that field.
structure Path where
  steps : List Nat
  short : steps.length < 100

def Path.flip (memo : Path) : Path := ⟨memo.steps.reverse, by simpa using memo.short⟩

def Path.rest (p : Path) : Path := ⟨p.steps.tail, by have := p.short; simp; omega⟩

structure Quote where
  lines : List Nat
  text : String.Slice

def Quote.trim (q : Quote) : Quote := { q with text := q.text.copy.trimAscii }

def Quote.source (q : Quote) : String := q.text.str

structure Initial where
  letter : Char
  count : Nat

def Initial.bump (i : Initial) : Initial := { i with count := i.count + 1 }

structure Label where
  text : String
  tags : List String

def Label.shout (l : Label) : Label := { l with text := (l.text ++ "!").push '?' }

def loud (ls : Array Label) : Array String := ls.map fun l => String.join (l.text :: l.tags) ++ "!"

-- Not other names: `i0` is also the index in the check of an Array.
def firstOf (i0 : Nat) (xs : Array (List Nat)) : Nat := i0 + xs.size

def sizes (i0 : Array Nat) (i1 : Array Nat × Array (Array Nat)) : Nat := i0.size + i1.1.size + i1.2.size

end Kept

namespace Spelled

abbrev limit := 7
abbrev Qty := Fin limit
structure Tag (α : Type) where
  id : Nat

def tagged (t : Tag Enums.Level) : Nat := t.id
def small (q : { q : Qty // q.val > 0 }) (k : { k : Nat // k < limit }) : Nat := q.val.val + k

end Spelled

end Fixture
