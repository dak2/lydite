namespace Programs.Numeric

def collatz (n : Nat) : String := Id.run do
  let mut best := (0, 0)
  for i in [1:n] do
    let mut x := i
    let mut steps := 0
    while x > 1 do
      x := if x % 2 == 0 then x / 2 else 3 * x + 1
      steps := steps + 1
    if steps > best.2 then best := (i, steps)
  return toString best

def fibBig (n : Nat) : String := Id.run do
  let mut (a, b) := (0, 1)
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return s!"{(toString a).length} {a % 1000000007}"

def gcdSum (n : Nat) : String :=
  toString ((List.range n).foldl (fun acc i => acc + Nat.gcd (i * 12) (i * 18 + 6)) 0)

def fnv (n : Nat) : String :=
  let s := String.ofList ((List.range n).map fun i => Char.ofNat (97 + i % 26))
  toString (s.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 1099511628211) (14695981039346656037 : UInt64))

def bits (n : Nat) : String := Id.run do
  let mut acc : UInt32 := 0
  let mut pop := 0
  for i in [0:n] do
    let x : UInt32 := (i.toUInt32 * (2654435761 : UInt32)) ^^^ (acc <<< (5 : UInt32))
    acc := acc + (x >>> (3 : UInt32))
    let mut y := x
    while y != 0 do
      pop := pop + 1
      y := y &&& (y - 1)
  return s!"{acc} {pop}"

def stats (n : Nat) : String :=
  let xs := (Array.range n).map fun i => (i.toFloat * 1.5).sin * 100
  let m := xs.foldl (· + ·) 0 / xs.size.toFloat
  let sd := (xs.foldl (fun a x => a + (x - m) ^ 2) 0 / xs.size.toFloat).sqrt
  s!"{(m * 1000).round / 1000} {(sd * 1000).round / 1000}"

end Programs.Numeric
