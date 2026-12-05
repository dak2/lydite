namespace Fixture

def add (a b : Nat) : Nat := a + b
def arith (a b : Nat) : Nat := a * b - a / (b + 1) + a % (b + 1)
def subSat (a b : Nat) : Nat := a - b
def divZero (a : Nat) : Nat := a / 0 + a % 0
def pow (a b : Nat) : Nat := a ^ b
def bits (a b : Nat) : Nat := (a &&& b) + (a ||| b) + (a ^^^ b) + (a <<< 3) + (a >>> 2)
def gcdLog (a b : Nat) : Nat := Nat.gcd a b + Nat.log2 a

def big : Nat := 2 ^ 128 + 7
def bigPlus (n : Nat) : Nat := big + n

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

def isEven (n : Nat) : Bool := n % 2 == 0
def both (a b : Bool) : Bool := a && b
def either (a b : Bool) : Bool := a || b
def choose (b : Bool) (x y : Nat) : Nat := if b then x else y
def cmp (a b : Nat) : Bool := a < b || (a == b && !isEven a)

def doubleAll (xs : List Nat) : List Nat := xs.map (· * 2)
def evens (xs : List Nat) : List Nat := xs.filter (· % 2 == 0)
def sumList (xs : List Nat) : Nat := xs.foldl (· + ·) 0
def rev (xs : List Nat) : List Nat := xs.reverse
def range (n : Nat) : List Nat := List.range n
def addAll (k : Nat) (xs : List Nat) : List Nat := xs.map (add k)
def zipSum (xs ys : List Nat) : List Nat := List.zipWith (· + ·) xs ys
def lengths (xss : List (List Nat)) : List Nat := xss.map List.length
def maxOf (xs : List Nat) : Nat := xs.foldl max 0
def firstBig (xs : List Nat) : Option Nat := xs.find? (· > 10)

def applyAll (fs : List (Nat → Nat)) (x : Nat) : Nat := fs.foldl (fun acc f => f acc) x
def pipeline (x : Nat) : Nat := applyAll [(· + 1), (· * 3), add 10, fun y => y - 2] x

def headBang (xs : List Nat) : Nat := xs.head!

end Fixture
