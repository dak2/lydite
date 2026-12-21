import Std

namespace Programs.Meter

def bucket (tick width : Int) : String :=
  s!"{tick / width},{tick % width}|{tick.ediv width},{tick.emod width}|{tick.tdiv width},{tick.tmod width}|{tick.fdiv width},{tick.fmod width}"

def splitCharge (amount : Int) (count : Nat) : List Int :=
  let q := amount.ediv count
  let extra := (amount.emod count).toNat
  (List.range count).map fun i => if i < extra then q + 1 else q

def balance (initial : Int) (changes : List Int) : Nat :=
  (changes.foldl (· + ·) initial).toNat

def audit (amount : Int) (count : Nat) : String :=
  let shares := splitCharge amount count
  s!"{shares} {balance 10 shares} {balance (-10) shares}"

def ticks (bits : Nat) : Nat :=
  2 ^ bits + 2 ^ (bits / 2) + 17

def rms (samples : List Int) : Nat :=
  let squares := samples.foldl (fun acc v => acc + v.natAbs ^ 2) 0
  Nat.sqrt (squares / samples.length)

def counter (n : Nat) : String :=
  let root := Nat.sqrt n
  s!"{n.log2 + 1} bits, root={root}, residual={n - root * root}"

def reading (x : Float) : String :=
  if x.isNaN then "NaN"
  else s!"{x} floor={x.floor} ceil={x.ceil} round={x.round} raw={x.toUInt64}"

def calibrate (offset gain : Float) : String :=
  reading (offset / gain)

def calibrationTable (gain : Float) : List String :=
  [0.0, -0.0, 0.5, -0.5, 2.5, -2.5, 1.0e-12, 1.0e24].map
    fun x => calibrate x gain

def report (bits : Nat) : String :=
  let n := ticks bits
  let m := Int.ofNat n
  let rows := [-m, -61, -60, -1, 0, 61, m].map fun t =>
    s!"{t} {bucket t 60} {bucket t (-60)} {bucket t 0} {audit t 3}"
  let bounds := [n * n - 1, n * n, n * n + 1].map counter
  String.intercalate "\n" (rows ++ bounds ++
    [s!"rms={rms [-m, 3, m]}"] ++ calibrationTable 1 ++ calibrationTable 0)

end Programs.Meter
