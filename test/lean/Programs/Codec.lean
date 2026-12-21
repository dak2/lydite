import Std

namespace Programs.Codec

-- Each run is a pair of unsigned base-128 integers (count, value).
private def put (out : ByteArray) (x : UInt32) : ByteArray := Id.run do
  let mut buf := out
  let mut v := x
  while v >= 128 do
    buf := buf.push (v.toUInt8 ||| 0x80)
    v := v >>> 7
  return buf.push v.toUInt8

def encode (xs : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut i := 0
  while i < xs.size do
    let v := xs[i]!
    let mut j := i + 1
    while j < xs.size && j - i < 0xffffffff && xs[j]! == v do
      j := j + 1
    out := put (put out (j-i).toUInt32) v
    i := j
  return out

private abbrev Reader := StateT Nat (Except String)

private def readWord (buf : ByteArray) : Reader UInt32 := do
  let mut v : UInt32 := 0
  for k in [0:5] do
    let i ← get
    if i >= buf.size then throw "truncated"
    let b := buf[i]!
    set (i+1)
    if k == 4 && b > 15 then throw "overflow"
    v := v ||| ((b &&& 0x7f).toUInt32 <<< (7*k).toUInt32)
    if b >>> 7 == 0 then
      if k > 0 && b == 0 then throw "overlong"
      return v
  throw "overflow"

private def parse (buf : ByteArray) (limit : Nat) : Reader (Array UInt32) := do
  let mut out := #[]
  while (← get) < buf.size do
    let count := (← readWord buf).toNat
    if count == 0 then throw "zero run"
    if out.size + count > limit then throw "limit"
    let v ← readWord buf
    for _ in [0:count] do out := out.push v
  return out

def decode (buf : ByteArray) (limit : Nat := 1000000) : Except String (Array UInt32) :=
  (parse buf limit).run' 0

def report (n : Nat) : String := Id.run do
  let bounds : Array UInt32 := #[0, 1, 127, 128, 16383, 16384, 0x80000000, 0xffffffff]
  let xs := (Array.range n).map fun i =>
    if i >= 24 && i < 154 then 0 else bounds[(i / 3) % bounds.size]!
  let buf := encode xs
  let digest := buf.data.foldl (fun (a : UInt32) b => a * 257 + b.toUInt32) 0
  let invalid : List (Array UInt8) :=
    [#[0], #[1, 128], #[128, 0], #[1, 255, 255, 255, 255, 16], #[9, 1]]
  let errors := invalid.map fun bytes =>
    match decode ⟨bytes⟩ 8 with
    | .ok _ => "accepted"
    | .error e => e
  return s!"bytes={buf.size} digest={digest} roundtrip={check xs && check bounds} errors={String.intercalate "," errors}"
where
  check (xs : Array UInt32) : Bool :=
    match decode (encode xs) xs.size with
    | .ok ys => xs == ys
    | .error _ => false

end Programs.Codec
