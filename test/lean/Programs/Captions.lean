import Std

namespace Programs.Captions

inductive Tag where
  | word (text : String)
  | number (value : Nat)
  | symbol (code : Nat)
  deriving DecidableEq, Ord, Repr, Inhabited

structure Hit where
  tag : Tag
  line : Nat
  byte : Nat
  deriving DecidableEq, Ord, Repr, Inhabited

def classify (c : Char) : Tag :=
  if c.isAlpha then .word (String.singleton c.toLower)
  else if c.isDigit then .number (c.toNat - '0'.toNat)
  else .symbol c.toNat

def scan (s : String) (line : Nat) : Array Hit := Id.run do
  let mut pos := s.startPos
  let mut hits := #[]
  for _ in [:s.length] do
    let some c := pos.get? | break
    let start := pos
    pos := pos.next!
    if c == '#' then break
    if c.isWhitespace then continue
    let tag :=
      if c.isAlpha then Tag.word (String.extract start pos).toLower
      else classify c
    hits := hits.push (Hit.mk tag line start.offset.byteIdx)
  return hits

def lowerBound (xs : Array Hit) (key : Hit) : Nat := Id.run do
  let mut lo := 0
  let mut hi := xs.size
  for _ in [:xs.size.log2 + 1] do
    if lo >= hi then break
    let mid := (lo + hi) / 2
    if compare xs[mid]! key == .lt then lo := mid + 1
    else hi := mid
  return lo

def insertHit (xs : Array Hit) (key : Hit) : Array Hit :=
  let i := lowerBound xs key
  if xs[i]? == some key then xs else xs.insertIdx! i key

def lines (s : String) : List String :=
  s.splitOn "🎬::"

def build (s : String) : Array Hit := Id.run do
  let mut xs := #[]
  for line in lines s, i in [:s.length + 1] do
    for hit in scan line i do
      xs := insertHit xs hit
  return xs

def nearby (xs : Array Hit) (tag : Tag) : List Hit := Id.run do
  let i := lowerBound xs ⟨tag, 0, 0⟩
  let mut out := []
  for hit in xs.toSubarray (i - 1) (min xs.size (i + 3)) do
    out := hit :: out
  return out.reverse

def first (xs : Array Hit) (tag : Tag) : Option Nat :=
  (xs.toList.map fun h => (h.tag, h.line)).lookup tag

def preview (s : String) (skip : Nat) : String :=
  ((s.drop skip).take 4).copy

def query (xs : Array Hit) (c : Char) : String :=
  let tag := classify c
  s!"{c} {first xs tag} {reprStr (nearby xs tag)}"

def sample (n : Nat) : String :=
  String.intercalate "🎬::" ("" :: (List.range n).map
    (fun i => s!"Été {i}猫🌙 Áa#cut🎬::") ++ [""])

def report (s : String) : String :=
  let xs := build s
  let previews := (lines s).map fun line => preview line 1
  String.intercalate "\n" ([s!"{xs.size} {reprStr previews}"] ++
    "aÉ猫🌙0?".toList.map (query xs))

def index (n : Nat) : String := report (sample n)

end Programs.Captions
