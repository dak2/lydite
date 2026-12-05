namespace Fixture

def add (a b : Nat) : Nat := a + b
def arith (a b : Nat) : Nat := a * b - a / (b + 1) + a % (b + 1)
def subSat (a b : Nat) : Nat := a - b
def divZero (a : Nat) : Nat := a / 0 + a % 0
def pow (a b : Nat) : Nat := a ^ b
def bits (a b : Nat) : Nat := (a &&& b) + (a ||| b) + (a ^^^ b) + (a <<< 3) + (a >>> 2)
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

namespace Unsupported

def pair (n : Nat) : Nat × Nat := (n, n)
def toU64 (n : Nat) : UInt64 := n.toUInt64
initialize counter : Nat ← pure 5
def useCounter (n : Nat) : Nat := counter + n

end Unsupported

end Fixture
