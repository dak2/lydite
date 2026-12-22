namespace Booking

structure Slot where
  start : Int
  stop : Int
  valid : start < stop
  deriving DecidableEq

def Slot.overlaps (a b : Slot) : Bool := a.start < b.stop && b.start < a.stop

theorem Slot.overlaps_iff (a b : Slot) :
    a.overlaps b ↔ ∃ t, (a.start ≤ t ∧ t < a.stop) ∧ (b.start ≤ t ∧ t < b.stop) := by
  have := a.valid; have := b.valid
  simp only [overlaps, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨max a.start b.start, ?_⟩
    omega
  · rintro ⟨t, h⟩
    omega

structure Reservation where
  id : Nat
  room : String
  guest : String
  slot : Slot

def Reservation.clashes (a b : Reservation) : Bool := a.room == b.room && a.slot.overlaps b.slot

-- Not a plain list with a theorem about `reserve`: the proof fields also cover a schedule Ruby builds.
structure Schedule where
  items : List Reservation
  nextId : Nat
  apart : items.Pairwise (fun a b => a.id ≠ b.id ∧ a.clashes b = false)
  fresh : ∀ r ∈ items, r.id < nextId

def empty : Schedule := ⟨[], 1, .nil, by simp⟩

inductive Refusal where
  | taken (other : Reservation)
  | unknownId (id : Nat)

def reserve (s : Schedule) (room guest : String) (slot : Slot) : Except Refusal Schedule :=
  let r : Reservation := { id := s.nextId, room, guest, slot }
  match h : s.items.find? (r.clashes ·) with
  | some other => .error (.taken other)
  | none =>
    have free : ∀ x ∈ s.items, r.clashes x = false := by simpa using h
    .ok {
      items := r :: s.items
      nextId := s.nextId + 1
      apart := .cons (fun x hx => ⟨Nat.ne_of_gt (s.fresh x hx), free x hx⟩) s.apart
      fresh := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (s.fresh x hx) }

theorem reserve_ok (s : Schedule) (room guest : String) (slot : Slot)
    (free : ∀ x ∈ s.items, x.room = room → slot.overlaps x.slot = false) :
    ∃ s', reserve s room guest slot = .ok s' := by
  simp only [reserve]
  split
  · next other h =>
    have hit := List.find?_some h
    have := free other (List.mem_of_find?_eq_some h)
    simp_all [Reservation.clashes]
  · exact ⟨_, rfl⟩

def cancel (s : Schedule) (id : Nat) : Except Refusal Schedule :=
  if s.items.any (·.id == id) then
    .ok { s with
      items := s.items.filter (·.id != id)
      apart := s.apart.filter _
      fresh := fun r h => s.fresh r (List.mem_filter.mp h).1 }
  else .error (.unknownId id)

def agenda (s : Schedule) (room : String) : List Reservation :=
  (s.items.filter (·.room == room)).mergeSort (·.slot.start ≤ ·.slot.start)

def openings (s : Schedule) (room : String) (start stop : Int) (length : Nat) : List Slot :=
  let gap (a b : Int) : List Slot := if h : a < b ∧ a + length ≤ b then [⟨a, b, h.1⟩] else []
  let step := fun ((gaps, free) : List Slot × Int) (r : Reservation) =>
    (gap free (min r.slot.start stop) ++ gaps, max free r.slot.stop)
  let (gaps, last) := (agenda s room).foldl step ([], start)
  (gap last stop ++ gaps).reverse

end Booking
