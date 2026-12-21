import Std

namespace Programs.Calendar

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving BEq, Ord, Hashable, Repr

def leap (year : Nat) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def monthDays (y m : Nat) : Nat :=
  match m with
  | 2 => if leap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

-- Day zero is Monday, 0001-01-01 in the proleptic Gregorian calendar.
def ordinal (d : Date) : Except String Nat := do
  if d.year == 0 then throw "year"
  let len := monthDays d.year d.month
  if len == 0 then throw "month"
  if d.day == 0 || d.day > len then throw "day"
  let y := d.year - 1
  let mut days := 365*y + y/4 - y/100 + y/400
  for m in [1:d.month] do days := days + monthDays d.year m
  return days + d.day - 1

def fromOrdinal (days : Nat) : Date :=
  let y := 400 * (days / 146097) + 1
  let r := days % 146097
  let centuries := min 3 (r / 36524)
  let s := r - centuries * 36524
  let years := min 3 ((s % 1461) / 365)
  let year := y + centuries * 100 + (s / 1461) * 4 + years
  locate year 1 (s % 1461 - years * 365) 11
where
  locate (y m r : Nat) : Nat → Date
    | 0 => ⟨y, m, r+1⟩
    | fuel+1 =>
      let len := monthDays y m
      if r < len then ⟨y, m, r+1⟩ else locate y (m+1) (r-len) fuel

def between (a b : Date) : Except String Int := do
  return Int.ofNat (← ordinal b) - Int.ofNat (← ordinal a)

def shift (d : Date) (delta : Int) : Except String Date := do
  let k := Int.ofNat (← ordinal d) + delta
  if k < 0 then throw "before epoch"
  return fromOrdinal k.toNat

def weekday (d : Date) : Except String String := do
  let names := #["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
  return names[(← ordinal d) % 7]!

def report (n : Nat) : String := Id.run do
  let mut mondays := 0
  let mut leaps := 0
  let mut total : Int := 0
  let mut failures := 0
  for i in [0:n] do
    let y := 2000 + i
    let d : Date := ⟨y, 2, 28⟩
    let march : Date := ⟨y, 3, 1⟩
    if let .ok "Mon" := weekday d then mondays := mondays + 1
    match shift d 1, between march d with
    | .ok ⟨_, 2, 29⟩, .ok (-2) => leaps := leaps + 1
    | .ok ⟨_, 3, 1⟩, .ok (-1) => pure ()
    | _, _ => failures := failures + 1
    match between d ⟨y+1, 2, 28⟩ with
    | .ok span => total := total + span
    | .error _ => failures := failures + 1
  let tests : List Date := [⟨0,1,1⟩, ⟨1,13,1⟩, ⟨1900,2,29⟩, ⟨2000,2,29⟩, ⟨400,12,31⟩]
  let results := tests.map fun d =>
    match ordinal d, weekday d with
    | .ok k, .ok w => if fromOrdinal k == d then w else "mismatch"
    | .error e, _ | _, .error e => e
  let underflow := match shift ⟨1,1,1⟩ (-1) with
    | .error e => e
    | .ok _ => "accepted"
  return s!"days={total} leaps={leaps} Mondays={mondays} failures={failures} edges={String.intercalate "," results},{underflow}"

end Programs.Calendar
