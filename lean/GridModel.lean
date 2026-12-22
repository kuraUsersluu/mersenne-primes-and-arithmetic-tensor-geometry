import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import GridDegree

/-!
# Polynomial degree for queries on all free coordinates

The finite set U indexes free coordinates. At i the target has values
0 through L i, where 0 denotes a hit. A query u uses the nonzero class
u i + 1. Its rational offset can absorb centering and the contributions
of any fixed targets outside U. The block I is a subset of U.
-/

namespace GridBlock

open Finset

def Legal (U : Finset ℕ) (L x : ℕ → ℕ) : Prop := ∀ i ∈ U, x i ≤ L i

def Probe (U : Finset ℕ) (L u : ℕ → ℕ) : Prop := ∀ i ∈ U, u i < L i

def answers (U : Finset ℕ) (u x : ℕ → ℕ) : ℚ :=
  ∑ i ∈ U, if u i + 1 = x i then (1:ℚ) else 0

def hits (I : Finset ℕ) (x : ℕ → ℕ) : ℕ :=
  (I.filter fun i => x i = 0).card

def occupied (I : Finset ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ i ∈ I, if x i = 0 then 0 else 1

theorem partition (I : Finset ℕ) (x : ℕ → ℕ) :
    hits I x + occupied I x = I.card := by
  unfold hits occupied
  have h0 : (I.filter fun i => x i = 0).card = ∑ i ∈ I, if x i = 0 then 1 else 0 := by
    simp [sum_boole]
  rw [h0, ← sum_add_distrib]
  have h (i : ℕ) : (if x i = 0 then 1 else 0) + (if x i = 0 then 0 else 1) = 1 := by
    split <;> decide
  simp [h]

/-- Finite sums of scalar multiples of products of at most d responses.
A probe may occur more than once. -/
inductive Degree (U : Finset ℕ) (L : ℕ → ℕ) : ℕ → ((ℕ → ℕ) → ℚ) → Prop
  | const {d} (a : ℚ) : Degree U L d (fun _ => a)
  | add {d f g} : Degree U L d f → Degree U L d g → Degree U L d (fun x => f x + g x)
  | step {d f u} (hu : Probe U L u) (a : ℚ) : Degree U L d f →
      Degree U L (d+1) (fun x => (answers U u x + a) * f x)

variable {U I : Finset ℕ} {L u x : ℕ → ℕ}

theorem legal_update (hx : Legal U L x) {i t : ℕ} (ht : t < L i) :
    Legal U L (Function.update x i (t+1)) := by
  intro q hq
  by_cases h : q = i
  · subst q
    simpa using Nat.succ_le_of_lt ht
  · rw [Function.update_of_ne h]
    exact hx q hq

private theorem sum_update {R : Type} [AddCommMonoid R] (w : ℕ → ℕ → R)
    {i v : ℕ} (hi : i ∈ U) (hz : w i (x i) = 0) :
    ∑ q ∈ U, w q (Function.update x i v q) = w i v + ∑ q ∈ U, w q (x q) := by
  rw [← add_sum_erase _ _ hi, ← add_sum_erase U (fun q => w q (x q)) hi,
    Function.update_self, hz, zero_add]
  congr 1
  exact sum_congr rfl fun q hq => by rw [Function.update_of_ne (mem_erase.mp hq).1]

theorem answers_update (u : ℕ → ℕ) {i : ℕ} (t : ℕ) (hi : i ∈ U) (hz : x i = 0) :
    answers U u (Function.update x i (t+1)) =
      (if u i = t then 1 else 0) + answers U u x := by
  simpa [answers] using sum_update (x := x) (v := t+1)
    (fun q z => if u q + 1 = z then (1:ℚ) else 0) hi (by simp [hz])

theorem occupied_update {i : ℕ} (t : ℕ) (hz : x i = 0) :
    occupied I (Function.update x i (t+1)) =
      (if i ∈ I then 1 else 0) + occupied I x := by
  by_cases hi : i ∈ I
  · simpa [occupied, hi] using sum_update (x := x) (v := t+1)
      (fun _ z => if z = 0 then (0:ℕ) else 1) hi (by simp [hz])
  · rw [if_neg hi, zero_add]
    apply sum_congr rfl
    intro q hq
    rw [Function.update_of_ne (show q ≠ i by rintro rfl; exact hi hq)]

#print axioms partition
#print axioms legal_update
#print axioms answers_update
#print axioms occupied_update

end GridBlock
