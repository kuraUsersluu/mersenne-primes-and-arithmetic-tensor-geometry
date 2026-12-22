import OrderComparison
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Reconstruction from a bounded number of simultaneous divisibilities

Fix the residue of the prime at the small prime powers. The remaining
data are a subset P of the larger primes. Its test f is arbitrary.
At cutoff b the expansion uses only subsets of cardinality less than b.
The constant 2^b in the error estimate is attained when P has size b.
-/
namespace Zhou.Orders
open Finset

variable {α : Type} [DecidableEq α]

noncomputable def difference (f : Finset α → ℝ) (S : Finset α) :=
  ∑ D ∈ S.powerset, (-1 : ℝ)^(S.card - D.card) * f D

noncomputable def reconstruction (f : Finset α → ℝ) (b : ℕ) (P : Finset α) :=
  ∑ S ∈ P.powerset, if S.card < b then difference f S else 0

private theorem difference_insert (f : Finset α → ℝ) {a : α} {S : Finset α}
    (ha : a ∉ S) :
    difference f (insert a S) = difference (fun D => f (insert a D) - f D) S := by
  unfold difference
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro D hD
  have hs := mem_powerset.mp hD
  have he := card_le_card hs
  rw [card_insert_of_notMem ha, card_insert_of_notMem (notMem_mono hs ha),
    show S.card + 1 - D.card = S.card - D.card + 1 by omega,
    Nat.add_sub_add_right, pow_succ]
  ring

omit [DecidableEq α] in
theorem difference_bound (f : Finset α → ℝ) (hf : ∀ D, |f D| ≤ 1) (S : Finset α) :
    |difference f S| ≤ 2^S.card := by
  unfold difference
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ S.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro D _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hf D
    _ = _ := by simp

private theorem reconstruction_insert (f : Finset α → ℝ) (b : ℕ)
    {a : α} {P : Finset α} (ha : a ∉ P) :
    reconstruction f (b+1) (insert a P) =
      reconstruction f (b+1) P + reconstruction (fun D => f (insert a D) - f D) b P := by
  unfold reconstruction
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl ?_
  intro S hS
  have h : a ∉ S := notMem_mono (mem_powerset.mp hS) ha
  simp only [card_insert_of_notMem h, Nat.add_lt_add_iff_right, difference_insert f h]

/-- The empty sum at b = 0 is included. -/
theorem reconstruction_error (f : Finset α → ℝ) {M : ℝ}
    (hf : ∀ D, |f D| ≤ M) (P : Finset α) (b : ℕ) :
    |f P - reconstruction f b P| ≤ M * 2^b * (P.card.choose b : ℝ) := by
  induction P using Finset.induction_on generalizing b f M with
  | empty =>
    cases b with
    | zero => simpa [reconstruction] using hf ∅
    | succ b => simp [reconstruction, difference]
  | @insert a P ha ih =>
    cases b with
    | zero => simpa [reconstruction] using hf (insert a P)
    | succ b =>
      have hg : ∀ D, |f (insert a D) - f D| ≤ 2*M := by
        intro D
        exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans (by linarith))
      rw [reconstruction_insert f b ha, card_insert_of_notMem ha, Nat.choose_succ_succ]
      calc
        _ = |(f P - reconstruction f (b+1) P) +
            ((f (insert a P) - f P) -
              reconstruction (fun D => f (insert a D) - f D) b P)| := by
              congr 1
              ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ih f hf (b+1))
            (ih (fun D => f (insert a D) - f D) hg b))
        _ = _ := by rw [Nat.cast_add, pow_succ]; ring

theorem reconstruction_exact (f : Finset α → ℝ) (hf : ∀ D, |f D| ≤ 1)
    {P : Finset α} {b : ℕ} (h : P.card < b) :
    f P = reconstruction f b P := by
  have he := reconstruction_error f hf P b
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

theorem reconstruction_sharp (P : Finset α) :
    ∃ f : Finset α → ℝ, (∀ D, |f D| ≤ 1) ∧
      |f P - reconstruction f P.card P| = 2^P.card := by
  let f : Finset α → ℝ := fun D => (-1 : ℝ) ^ D.card
  have hf (D : Finset α) : |f D| ≤ 1 := by simp [f, abs_pow]
  have step : reconstruction f (P.card+1) P = reconstruction f P.card P + difference f P := by
    have he : difference f P =
        ∑ S ∈ P.powerset, if S = P then difference f P else 0 := by simp
    unfold reconstruction
    rw [he, ← sum_add_distrib]
    apply sum_congr rfl
    intro S hS
    have hs := mem_powerset.mp hS
    by_cases e : S = P
    · simp [e]
    · have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,e⟩)
      simp [e, h, Nat.lt_succ_of_lt h]
  refine ⟨f,hf,?_⟩
  rw [reconstruction_exact f hf (Nat.lt_succ_self P.card), step, add_sub_cancel_left]
  have he : difference f P = ∑ _D ∈ P.powerset, (-1 : ℝ) ^ P.card := by
    apply sum_congr rfl
    intro D hD
    unfold f
    rw [← pow_add, Nat.sub_add_cancel (card_le_card (mem_powerset.mp hD))]
  rw [he]
  simp [abs_mul, abs_pow]

#print axioms difference_bound
#print axioms reconstruction_error
#print axioms reconstruction_exact
#print axioms reconstruction_sharp
end Zhou.Orders
