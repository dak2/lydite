namespace Fixture.Whole

abbrev Score := Nat

structure Player where
  name : String
  score : Score
  deriving Repr, BEq

instance : ToString Player := ⟨fun p => s!"{p.name}: {p.score}"⟩

def Player.bump (p : Player) (by_ : Score := 1) : Player := { p with score := p.score + by_ }

def best (ps : List Player) : Option Player := ps.foldl (fun b p => if b.any (·.score ≥ p.score) then b else some p) none

def describe (p : Player) : String := toString p ++ " " ++ toString (repr p)

private def hidden (n : Nat) : Nat := n + 1

def visible (n : Nat) : Nat := hidden n * 2

def add' (a b : Nat) : Nat := a + b

def raise (n : Nat) : Nat := n

def sumSquares (n : Nat) : Nat := n * n

def sum_squares (n : Nat) : Nat := n * n + 1

def packed (xs : Array Float) : Nat := (ShareCommon.shareCommon' xs).size

def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

structure Clash where
  fooBar : Nat
  foo_bar : Nat

def Clash.sum (c : Clash) : Nat := c.fooBar + c.foo_bar

def spread (n : Nat) : List Nat := go n []
where
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | n + 1, acc => go n (step n :: acc)
  step (n : Nat) : Nat :=
    let rec grow (k : Nat) : Nat := if k = 0 then 1 else grow (k - 1) * 2
    grow n
  tick : StateM Nat Unit := modify (· + 1)

def spread.twice (n : Nat) : List Nat := spread n ++ spread n

noncomputable def chosen : Nat := Classical.choice ⟨1⟩

def Packed (n : Nat) : Prop := (ShareCommon.shareCommon' #[n]).size = 1

instance : DecidablePred Packed := fun n => inferInstanceAs (Decidable (_ = _))

def unwrap (x : {n : Nat // Packed n}) : Nat := x.val

def half' (x : {n : Nat // n % 2 = 0}) : Nat := x.val / 2

def half (x : {n : Nat // n % 2 = 0}) : Nat := x.val / 2

syntax "whole_term" : term

initialize hits : IO.Ref Nat ← IO.mkRef 0

def fastId (n : Nat) : Nat := n

@[implemented_by fastId] def slowId (n : Nat) : Nat := n

theorem visible_pos (n : Nat) : 0 < visible n := by simp [visible, hidden]

end Fixture.Whole
