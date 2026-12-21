import Std

namespace Programs.Packets

structure Key where
  source : UInt16
  serial : UInt64
  deriving BEq, Hashable

structure Packet where
  key : Key
  body : String

def rotate (x k : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> (64 - k))

def fingerprint (p : Packet) : UInt64 := Id.run do
  let mut h := p.key.serial ^^^ 0xcbf29ce484222325
  for b in p.body.toUTF8 do
    h := (h ^^^ b.toUInt64) * 0x100000001b3
  return rotate h (p.key.source.toUInt64 % 64) + p.key.serial

def packet (i : Nat) : Packet :=
  let src := (i % 67).toUInt16
  let seqNo := 0xfffffffffffffff0 + (i / 3).toUInt64
  ⟨⟨src, seqNo⟩, s!"rx:{i}:µs"⟩

def traffic (n : Nat) : Array Packet := Id.run do
  let mut out := #[]
  for i in [:n] do
    let p := packet i
    out := out.push p
    if i % 4 == 0 then out := out.push p
    if i % 9 == 0 then out := out.push { p with body := "retry" }
    if i >= 32 then out := out.push (packet (i - 32))
  return out

def replay (stream : Array Packet) (capacity : Nat) : String := Id.run do
  let mut cache : Std.HashMap Key UInt64 := ∅
  let mut fifo : Array Key := #[]
  let mut head := 0
  let mut duplicates := 0
  let mut conflicts := 0
  let mut digest : UInt64 := 0
  for p in stream do
    let h := fingerprint p
    if let some old := cache[p.key]? then
      if old == h then duplicates := duplicates + 1
      else conflicts := conflicts + 1
      continue
    cache := cache.insert p.key h
    fifo := fifo.push p.key
    digest := rotate digest 13 ^^^ h
    if cache.size > capacity then
      if let some key := fifo[head]? then
        cache := cache.erase key
        head := head + 1
  return s!"{fifo.size}/{duplicates}/{conflicts}/{cache.size}/{digest}"

def firstConflict (stream : Array Packet) : Option Nat := Id.run do
  let mut seen : Std.HashMap Key UInt64 := ∅
  for p in stream, i in [:stream.size] do
    let h := fingerprint p
    if let some old := seen[p.key]? then
      if old != h then return some i
      continue
    seen := seen.insert p.key h
  return none

def shard (h : UInt64) (bits : Nat) : Nat :=
  (h >>> (64 - bits.toUInt64)).toNat

def histogram (n : Nat) : Array Nat := Id.run do
  let mut bins := Array.replicate 16 0
  for i in [:n] do
    bins := bins.modify (shard (fingerprint (packet i)) 4) (· + 1)
  return bins

def chain (remaining : Nat) (h : UInt64) : UInt64 :=
  match remaining with
  | 0 => h
  | n + 1 => chain n (rotate (h * 0x9e3779b97f4a7c15 + n.toUInt64) 31)

def report (n : Nat) : String :=
  let stream := traffic n
  let rows := [0, 1, 32, 33, 128].map (replay stream)
  s!"{firstConflict stream} {histogram n} {chain n 1}\n" ++
    String.intercalate "\n" rows

end Programs.Packets
