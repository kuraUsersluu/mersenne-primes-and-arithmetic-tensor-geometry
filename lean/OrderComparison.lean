import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A decreasing restriction and the largest exceptional prime

The last section of *Small prime divisors of multiplicative orders and prime
factors of Mersenne numbers*. The two vectors have coordinates A and B.
The replacement on I keeps only whether the first exponent is positive
and uses that bit for both exponents. Coordinates outside I stay fixed.

The test can depend on additional data through its first argument x.
No distributional or independence hypothesis is used in the finite
comparison. OrderArithmetic specializes the estimate to actual orders.
-/

namespace Zhou.Orders
open Finset

abbrev Vector := ℕ → ℕ

def bit (n : ℕ) : ℕ := if 0 < n then 1 else 0

def replaceOn (I : Finset ℕ) (a v : Vector) : Vector :=
  fun i => if i ∈ I then bit (a i) else v i

def above (I : Finset ℕ) (i : ℕ) (a : Vector) : Vector :=
  fun j => if j ∈ I ∧ i < j then bit (a j) else 0

def exceptional (a b : Vector) (i : ℕ) :=
  2 ≤ a i ∨ (1 ≤ a i ∧ b i = 0)

def Decreasing (D : Vector → Prop) : Prop :=
  ∀ ⦃u v : Vector⦄, u ≤ v → D v → D u

theorem at_good {a b : Vector} {i : ℕ} (hb : b i ≤ a i)
    (hg : ¬ exceptional a b i) : a i = bit (a i) ∧ b i = bit (a i) := by
  unfold exceptional at hg
  unfold bit
  split <;> omega

/-- Only the condition on the larger primes is retained. -/
theorem largest_exception {I : Finset ℕ} {D : Vector → Prop}
    {a b : Vector} (hab : b ≤ a) (hd : Decreasing D)
    (ht : D b ∨ D (replaceOn I a b))
    (hne : a ≠ replaceOn I a a ∨ b ≠ replaceOn I a b) :
    ∃ i ∈ I, exceptional a b i ∧ D (above I i a) := by
  classical
  let S := I.filter (exceptional a b)
  have hs : S.Nonempty := by
    by_contra h
    have good (i : ℕ) (hi : i ∈ I) : ¬ exceptional a b i :=
      fun hbad => h ⟨i, mem_filter.mpr ⟨hi, hbad⟩⟩
    rcases hne with hne | hne
    · apply hne
      funext i
      by_cases hi : i ∈ I
      · simpa [replaceOn, hi] using (at_good (hab i) (good i hi)).1
      · simp [replaceOn, hi]
    · apply hne
      funext i
      by_cases hi : i ∈ I
      · simpa [replaceOn, hi] using (at_good (hab i) (good i hi)).2
      · simp [replaceOn, hi]
  let i := S.max' hs
  have hi : i ∈ S := max'_mem S hs
  obtain ⟨hiI, hib⟩ := mem_filter.mp hi
  refine ⟨i, hiI, hib, ?_⟩
  rcases ht with ht | ht
  · apply hd _ ht
    intro j
    unfold above
    split
    · next h =>
        have hg : ¬ exceptional a b j := fun hj =>
          Nat.not_le_of_gt h.2 (le_max' S j (mem_filter.mpr ⟨h.1, hj⟩))
        exact (at_good (hab j) hg).2.ge
    · exact Nat.zero_le _
  · apply hd _ ht
    intro j
    unfold above
    split
    · next h => simp [replaceOn, h.1]
    · exact Nat.zero_le _

variable {Ω : Type} (X : Finset Ω) (w : Ω → ℝ)

noncomputable def onEvent (P : Prop) (v : ℝ) : ℝ := by
  classical
  exact if P then v else 0

/-- Unnormalized mass on a finite set. -/
noncomputable def mass (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ x ∈ X, onEvent (P x) (w x)

theorem largest_bound (I : Finset ℕ) (D : Vector → Prop) (hd : Decreasing D)
    (A B : Ω → Vector) (hab : ∀ x ∈ X, B x ≤ A x) (hw : ∀ x ∈ X, 0 ≤ w x)
    (F : Ω → Vector → Vector → ℝ) (hf : ∀ x ∈ X, ∀ a b, |F x a b| ≤ 1)
    (hs : ∀ x ∈ X, ∀ a b, ¬D b → F x a b = 0) :
    |(∑ x ∈ X, w x * F x (A x) (B x)) -
     (∑ x ∈ X, w x * F x (replaceOn I (A x) (A x)) (replaceOn I (A x) (B x)))| ≤
    2 * ∑ i ∈ I, mass X w (fun x => exceptional (A x) (B x) i ∧ D (above I i (A x))) := by
  classical
  unfold mass
  rw [← sum_sub_distrib, sum_comm, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  let f := F x (A x) (B x)
  let g := F x (replaceOn I (A x) (A x)) (replaceOn I (A x) (B x))
  let c := fun i => onEvent (exceptional (A x) (B x) i ∧ D (above I i (A x))) (w x)
  change |w x * f - w x * g| ≤ 2 * ∑ i ∈ I, c i
  have hc : ∀ i ∈ I, 0 ≤ c i := by
    intro i _
    unfold c onEvent
    split
    · exact hw x hx
    · exact le_rfl
  by_cases he : f = g
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg hc)
  have hd' : D (B x) ∨ D (replaceOn I (A x) (B x)) := by
    by_contra! h
    exact he ((hs x hx _ _ h.1).trans (hs x hx _ _ h.2).symm)
  have hn : A x ≠ replaceOn I (A x) (A x) ∨ B x ≠ replaceOn I (A x) (B x) := by
    by_contra! h
    exact he (congrArg₂ (F x) h.1 h.2)
  obtain ⟨i, hi, hib⟩ := largest_exception (hab x hx) hd hd' hn
  have hm : w x ≤ ∑ j ∈ I, c j := by
    have hci : c i = w x := by simp [c, onEvent, hib]
    exact hci.ge.trans (single_le_sum hc hi)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw x hx)]
  have hfg : |f - g| ≤ 2 := by
    refine (abs_sub f g).trans ?_
    have hu : |f| ≤ 1 := hf x hx _ _
    have hv : |g| ≤ 1 := hf x hx _ _
    linarith
  calc
    _ ≤ w x * 2 := mul_le_mul_of_nonneg_left hfg (hw x hx)
    _ = 2 * w x := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

#print axioms at_good
#print axioms largest_exception
#print axioms largest_bound

end Zhou.Orders
