import DiagonalCRTTable
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing the change over candidate primes

The entries of the centered sum are (JX/L) times the entries of T in
the paper. The formulas hold for the same v as the individual tests.
-/

namespace Zhou.DiagonalCRT

open Finset

variable {ι : Type*}

/-- In the application m q is the order of the quotient at q. -/
def centered (K : Type*) [Field K] (A : Finset ℕ) (m p : ℕ → ℕ) (r s : ι → ℕ)
    (v : ℕ) (i j h : ι) : K :=
  ∑ q ∈ A, ((Y p r s v q i j h : K) - 1 / (m q : K))

variable [DecidableEq ι] {C G S : Finset ℕ} {p : ℕ → ℕ} {r s : ι → ℕ} {v : ℕ}

/-- The integer identity holds on every intermediate set of primes. -/
theorem Realizes.sum_change (hv : Realizes C S p r s v) (hG : G ⊆ C) (hS : S ⊆ G)
    (i j h : ι) :
    (∑ q ∈ G, (Y p r s v q i j h - Y p r s 1 q i j h)) =
      if i = j ∧ j = h then (S.card : ℤ) else 0 := by
  calc
    _ = ∑ q ∈ G, (if q ∈ S ∧ i = j ∧ j = h then (1 : ℤ) else 0) :=
      sum_congr rfl fun q hq => hv.change q (hG hq) i j h
    _ = _ := by
      by_cases hd : i = j ∧ j = h
      · simp only [hd, and_true, if_true, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hS]
      · simp only [hd, and_false, if_false, sum_const_zero]

variable (K : Type*) [Field K]

theorem Realizes.centered_difference (hv : Realizes C S p r s v) (hG : G ⊆ C)
    (hS : S ⊆ G) (m : ℕ → ℕ) (i j h : ι) :
    centered K G m p r s v i j h - centered K G m p r s 1 i j h =
      if i = j ∧ j = h then (S.card : K) else 0 := by
  have he := congrArg (fun z : ℤ => (z : K)) (hv.sum_change hG hS i j h)
  rw [centered, centered, ← sum_sub_distrib]
  simpa only [Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero,
    sub_sub_sub_cancel_right] using he

/-- All contributions from C outside S cancel, regardless of the
original table there. -/
theorem Realizes.total_difference (hv : Realizes C S p r s v) (m : ℕ → ℕ) (i j h : ι) :
    centered K C m p r s v i j h - centered K C m p r s 1 i j h =
      if i = j ∧ j = h then (S.card : K) else 0 :=
  hv.centered_difference K (Finset.Subset.refl _) hv.subset m i j h

/-- On G the two arrays are the constant array with entry -F_G and
that same array plus |S| times the diagonal. -/
theorem Realizes.on_good (hv : Realizes C S p r s v) (hG : G ⊆ C) (hS : S ⊆ G)
    (hmiss : ∀ q ∈ G, ∀ i j h, Y p r s 1 q i j h = 0) (m : ℕ → ℕ) (i j h : ι) :
    centered K G m p r s 1 i j h = -(∑ q ∈ G, 1 / (m q : K)) ∧
    centered K G m p r s v i j h =
      (if i = j ∧ j = h then (S.card : K) else 0) - ∑ q ∈ G, 1 / (m q : K) := by
  have h₀ : centered K G m p r s 1 i j h = -(∑ q ∈ G, 1 / (m q : K)) := by
    rw [centered, sum_sub_distrib, sum_eq_zero (fun q hq => by
      rw [hmiss q hq i j h, Int.cast_zero]), zero_sub]
  exact ⟨h₀, (sub_eq_iff_eq_add.mp (hv.centered_difference K hG hS m i j h)).trans
    (by rw [h₀, sub_eq_add_neg])⟩

#print axioms Realizes.sum_change
#print axioms Realizes.centered_difference
#print axioms Realizes.total_difference
#print axioms Realizes.on_good

end Zhou.DiagonalCRT
