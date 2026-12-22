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

private def Reservation.startsBefore (a b : Reservation) : Bool :=
  a.room < b.room || (a.room == b.room && a.slot.start ≤ b.slot.start)

private def Reservation.endsBefore (a b : Reservation) : Bool :=
  a.room < b.room || (a.room == b.room && a.slot.stop ≤ b.slot.start)

private def neighbors {α : Type} (r : α → α → Bool) : List α → Bool
  | a :: b :: rest => r a b && neighbors r (b :: rest)
  | _ => true

private def allApart (items : List Reservation) : Bool :=
  neighbors (·.id < ·.id) (items.mergeSort (·.id ≤ ·.id)) &&
  neighbors Reservation.endsBefore (items.mergeSort Reservation.startsBefore)

theorem neighbors_iff {α : Type} {r : α → α → Bool} (trans : ∀ a b c, r a b → r b c → r a c) :
    ∀ xs : List α, neighbors r xs ↔ xs.Pairwise (r · ·)
  | [] | [_] => by simp [neighbors]
  | a :: b :: rest => by
    rw [neighbors, Bool.and_eq_true, neighbors_iff trans (b :: rest), List.pairwise_cons (a := a)]
    refine ⟨fun ⟨ab, bs⟩ => ⟨fun c hc => ?_, bs⟩, fun ⟨as, bs⟩ => ⟨as b (.head _), bs⟩⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ab
    · exact trans a b c ab ((List.pairwise_cons.mp bs).1 c hc)

theorem sorted_neighbors_iff {α : Type} {order adjacent : α → α → Bool} {everyPair : α → α → Prop}
    (total : ∀ a b, order a b || order b a) (order_trans : ∀ a b c, order a b → order b c → order a c)
    (adjacent_trans : ∀ a b c, adjacent a b → adjacent b c → adjacent a c)
    (symm : ∀ {a b}, everyPair a b → everyPair b a)
    (adjacent_iff : ∀ {a b}, order a b → (adjacent a b ↔ everyPair a b)) (xs : List α) :
    neighbors adjacent (xs.mergeSort order) ↔ xs.Pairwise everyPair := by
  have sorted := List.pairwise_mergeSort order_trans total xs
  rw [neighbors_iff adjacent_trans, ← (List.mergeSort_perm xs order).pairwise_iff symm]
  exact ⟨fun h => (sorted.and h).imp fun ⟨ab, h⟩ => (adjacent_iff ab).mp h,
    fun h => (sorted.and h).imp fun ⟨ab, h⟩ => (adjacent_iff ab).mpr h⟩

theorem allApart_iff (items : List Reservation) :
    allApart items ↔ items.Pairwise (fun a b => a.id ≠ b.id ∧ a.clashes b = false) := by
  rw [allApart, Bool.and_eq_true, List.pairwise_and_iff]
  refine and_congr (sorted_neighbors_iff ?_ ?_ ?_ Ne.symm ?_ items) (sorted_neighbors_iff ?_ ?_ ?_ ?_ ?_ items)
  case refine_1 | refine_2 | refine_3 | refine_4 => simp; omega
  all_goals simp only [Reservation.startsBefore, Reservation.endsBefore, Reservation.clashes, Slot.overlaps, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  · intro a b
    rcases Std.lt_trichotomy a.room b.room with h | h | h
    · exact .inl (.inl h)
    · exact (Int.le_total a.slot.start b.slot.start).imp (.inr ⟨h, ·⟩) (.inr ⟨h.symm, ·⟩)
    · exact .inr (.inl h)
  · rintro a b c (ab | ⟨ab, h⟩) (bc | ⟨bc, k⟩)
    · exact .inl (Std.lt_trans ab bc)
    · exact .inl (bc ▸ ab)
    · exact .inl (ab ▸ bc)
    · exact .inr ⟨ab.trans bc, by omega⟩
  · rintro a b c (ab | ⟨ab, h⟩) (bc | ⟨bc, k⟩)
    · exact .inl (Std.lt_trans ab bc)
    · exact .inl (bc ▸ ab)
    · exact .inl (ab ▸ bc)
    · have := b.slot.valid
      exact .inr ⟨ab.trans bc, by omega⟩
  · rintro a b (h | h)
    · exact .inl (Ne.symm h)
    · exact .inr h.symm
  · rintro a b (h | ⟨h, k⟩)
    · simp [h, Std.ne_of_lt h]
    · have := a.slot.valid; have := b.slot.valid
      simp [h, Std.lt_irrefl]
      omega

-- Not the default instance, which compares every pair: `Schedule.new` runs this in Ruby.
instance (priority := high) decidableApart (items : List Reservation) :
    Decidable (items.Pairwise (fun a b => a.id ≠ b.id ∧ a.clashes b = false)) :=
  decidable_of_iff _ (allApart_iff items)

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
