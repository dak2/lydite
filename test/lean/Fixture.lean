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

namespace Unsupported

def branch (n : Nat) : Nat := if n = 0 then 1 else n
def toU64 (n : Nat) : UInt64 := n.toUInt64

end Unsupported

end Fixture
