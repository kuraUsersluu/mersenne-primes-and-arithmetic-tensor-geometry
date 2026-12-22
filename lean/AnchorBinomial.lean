import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum

/-!
# A lower bound on a binomial coefficient

The term of index k is largest in the expansion of (k + (m − k))^m.
The comparison is over the naturals. Only the last step uses logarithms,
with entropy measured in nats.
-/

namespace BinaryAnchor

open Finset

/-- The largest summand is at least a fraction 1/(m+1) of the sum. -/
theorem largest_term {m k : ℕ} (hm : k < m) :
    m^m ≤ (m+1) * (k^k * (m-k)^(m-k) * m.choose k) := by
  let T (i : ℕ) := k^i * (m-k)^(m-i) * m.choose i
  have step (i : ℕ) (hi : i < m) :
      T (i+1) * ((i+1)*(m-k)) = T i * ((m-i)*k) := by
    unfold T
    calc
      _ = k^i * (m-k)^(m-(i+1)+1) * (m.choose (i+1)*(i+1)) * k := by
        rw [pow_succ, pow_succ]
        ring
      _ = _ := by
        rw [Nat.choose_succ_right_eq, show m-(i+1)+1 = m-i by omega]
        ring
  have largest (i : ℕ) (hi : i ≤ m) : T i ≤ T k := by
    rcases le_total i k with h|h
    · clear hi
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i h ih =>
        apply le_trans _ ih
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.succ_pos i) (Nat.sub_pos_of_lt hm))
        rw [step i (by omega), mul_comm (m-i)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h (by omega))
    · induction i,h using Nat.le_induction with
      | base => exact le_rfl
      | succ i h ih =>
        apply le_trans _ (ih (by omega))
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.succ_pos i) (Nat.sub_pos_of_lt hm))
        rw [step i hi, mul_comm (m-i)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  calc
    m^m = (k+(m-k))^m := by rw [Nat.add_sub_of_le hm.le]
    _ = ∑ i ∈ range (m+1), T i := by simp only [add_pow, Nat.cast_id, T]
    _ ≤ ∑ _i ∈ range (m+1), T k := sum_le_sum fun i hi =>
        largest i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

/-- Entropy bound for a Hamming sphere with 0 < k < m. -/
theorem volume {m k : ℕ} (hk : 0 < k) (hm : k < m) :
    (m:ℝ) * Real.binEntropy ((k:ℝ)/m) ≤ Real.log ((m:ℝ)+1) + Real.log (Nat.choose m k) := by
  have h₁ : (0:ℝ) < k := by exact_mod_cast hk
  have h₂ : (k:ℝ) < m := by exact_mod_cast hm
  have hm₀ := h₁.trans h₂
  have h₃ := sub_pos.mpr h₂
  have hc : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hm.le
  have h : (m:ℝ)^m ≤ (m+1:ℝ) * ((k:ℝ)^k * ((m:ℝ)-k)^(m-k) * m.choose k) := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (largest_term hm)
    push_cast [Nat.cast_sub hm.le] at h'
    exact h'
  have hb := Real.log_le_log (pow_pos hm₀ m) h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hm.le] at hb
  have he : (1:ℝ) - (k:ℝ)/m = ((m:ℝ)-k)/m := by
    rw [sub_div, div_self hm₀.ne']
  rw [Real.binEntropy,he,Real.log_inv,Real.log_inv,Real.log_div h₁.ne' hm₀.ne',
    Real.log_div h₃.ne' hm₀.ne',mul_add,← mul_assoc,← mul_assoc, mul_div_cancel₀ _ hm₀.ne',
    mul_div_cancel₀ _ hm₀.ne']
  linarith only [hb]

#print axioms largest_term
#print axioms volume

end BinaryAnchor
