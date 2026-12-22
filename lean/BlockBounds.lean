import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Discrete approximation and unequal block sizes

Finite inequalities used in the paper on polynomial approximation.
The logarithmic bound is proved by repeated square roots. The two
inequalities for the sorted errors use zero-based indices in Lean.
-/

namespace Zhou.Approximation

open Finset Real

private theorem log_step (y : ℝ) (hy : 1 ≤ y) :
    2 * (y ^ 2 - 1) / (y ^ 2 + 1) ≤ 2 * (2 * (y - 1) / (y + 1)) := by
  have hpos : 0 < y := by linarith
  have h := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (y - 1))
  field_simp
  nlinarith only [h]

private theorem log_approx (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) - log x ≤ (x - 1) ^ 2 / ((n : ℝ) + 1) := by
  induction n generalizing x with
  | zero =>
    have hp : 0 < x := by linarith
    calc
      _ ≤ 2 * (x - 1) / (x + 1) - (1 - x⁻¹) :=
        sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hp) _
      _ = (x - 1) ^ 2 / (x * (x + 1)) := by field_simp; ring
      _ ≤ _ := by
        simp only [Nat.cast_zero, zero_add, div_one]
        exact div_le_self (sq_nonneg _) (by nlinarith)
  | succ n ih =>
    have hp : 0 < x := by linarith
    have hs := Real.sq_sqrt hp.le
    have hs1 : 1 ≤ √x := by nlinarith [Real.sqrt_nonneg x]
    have hsq : 4 * (√x - 1) ^ 2 ≤ (x - 1) ^ 2 := by
      have h : 2 * (√x - 1) ≤ x - 1 := by nlinarith [sq_nonneg (√x - 1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x - 1 + 2 * (√x - 1) by linarith)]
    have hstep := log_step (√x) hs1
    rw [hs] at hstep
    calc
      _ ≤ 2 * ((√x - 1) ^ 2 / ((n : ℝ) + 1)) := by
        linarith [ih (√x) hs1, Real.log_sqrt hp.le]
      _ ≤ _ := by
        rw [Nat.cast_succ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg (sq_nonneg (√x - 1)) (Nat.cast_nonneg (α := ℝ) n)]

/-- The inequality behind the exponential upper bound for one block. -/
theorem log_lower (x : ℝ) (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ log x := by
  by_contra! h
  let δ := 2 * (x - 1) / (x + 1) - log x
  have hd : 0 < δ := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - 1) ^ 2 / δ)
  have ht : (x - 1) ^ 2 < (n : ℝ) * δ := (div_lt_iff₀ hd).mp hn
  have he : δ ≤ (x - 1) ^ 2 / ((n : ℝ) + 1) := log_approx n x hx
  have he' := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp he
  nlinarith only [he', ht, hd]

/-- Writing the factorial ratio as a product of consecutive quotients. -/
theorem log_ratio_lower (D : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ D) :
    (n : ℝ) ^ 2 / (D + 1 / 2) ≤
      ∑ i ∈ range n, log ((D + (i : ℝ) + 1) / (D - i)) := by
  have hD : 0 ≤ D := le_trans (Nat.cast_nonneg _) hn
  have hsum : ∑ i ∈ range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← hsum, div_eq_mul_inv, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  have hiD : (i : ℝ) < D :=
    lt_of_lt_of_le (Nat.cast_lt.mpr (mem_range.mp hi)) hn
  have hpos : 0 < D - i := sub_pos.mpr hiD
  have h : 1 ≤ (D + (i : ℝ) + 1) / (D - i) := by
    rw [le_div_iff₀ hpos]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  apply le_trans _ (log_lower _ h)
  have hp : 0 < (D + (i : ℝ) + 1) / (D - i) + 1 := by linarith
  apply le_of_eq
  field_simp
  ring

/-- After sorting, any prefix of length j+1 costs at least (j+1) times
its last error. Values beyond the final block are irrelevant. -/
theorem prefix_lower (e : ℕ → ℝ) (N j : ℕ) (hj : j < N)
    (hpos : ∀ i < N, 0 ≤ e i)
    (hsort : ∀ i < N, ∀ k < N, i ≤ k → e k ≤ e i) :
    ((j : ℝ) + 1) * e j ≤ ∑ i ∈ range N, e i := by
  calc
    _ = ∑ _i ∈ range (j+1), e j := by simp
    _ ≤ ∑ i ∈ range (j+1), e i := by
      apply sum_le_sum
      intro i hi
      have hij := Nat.le_of_lt_succ (mem_range.mp hi)
      exact hsort i (hij.trans_lt hj) j hj hij
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hj))
      exact fun i hi _ => hpos i (mem_range.mp hi)

/-- A bound on each weighted error gives a bound for their sum, with
only a harmonic factor. -/
theorem harmonic_upper (e : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (h : ∀ i < N, ((i : ℝ) + 1) * e i ≤ B) :
    ∑ i ∈ range N, e i ≤ B * ∑ i ∈ range N, (1 / ((i : ℝ) + 1)) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
  exact h i (mem_range.mp hi)

#print axioms log_ratio_lower
#print axioms prefix_lower
#print axioms harmonic_upper

end Zhou.Approximation
