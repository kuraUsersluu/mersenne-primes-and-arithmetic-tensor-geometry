import OrderComparison
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Truncation of the part of the index supported on the small primes

For each observation x, F x e is the value assigned to the recorded
vector and the proposed index e. The weight w need not have total mass
one. Use B = floor(T^(1/4)) in the paper. The last inequality leaves the
index tail and the divisibility probabilities as separate inputs.
-/

namespace Zhou.Orders
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def coefficient (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ m.divisors, (μ (m / e) : ℝ) * F e

theorem divisor_inversion (F : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ n.divisors, coefficient F m = F n := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := coefficient F)
      (g := F)).mpr _ n hn
  intro k _
  exact Nat.sum_divisorsAntidiagonal' (n := k) (fun i j => (μ i : ℝ) * F j)

theorem coefficient_bound {F : ℕ → ℝ} (hF : ∀ e > 0, |F e| ≤ 1) (m : ℕ) :
    |coefficient F m| ≤ (m.divisors.card : ℝ) := by
  calc
    _ ≤ ∑ e ∈ m.divisors, |(μ (m / e) : ℝ) * F e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ m.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro e he
      have hu : |(μ (m/e) : ℝ)| ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or (m/e) with h | h | h <;> simp [h]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hF e (Nat.pos_of_mem_divisors he))
    _ = _ := by simp

noncomputable def partialValue (F : ℕ → ℝ) (T n : ℕ) :=
  ∑ m ∈ Icc 1 T, if m ∣ n then coefficient F m else 0

theorem exact_before_cutoff (F : ℕ → ℝ) {T n : ℕ} (hn : 0 < n) (ht : n ≤ T) :
    partialValue F T n = F n := by
  have h : (Icc 1 T).filter (· ∣ n) = n.divisors := by
    ext m
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun hm => ⟨hm.2, hn.ne'⟩
    · intro hm
      exact ⟨⟨Nat.pos_of_dvd_of_pos hm.1 hn, (Nat.le_of_dvd hn hm.1).trans ht⟩, hm.1⟩
  rw [partialValue, ← sum_filter, h, divisor_inversion F n hn]

private theorem split_bound {F : ℕ → ℝ} (hF : ∀ e > 0, |F e| ≤ 1)
    {T B n : ℕ} (hb : B ≤ T) (hn : 0 < n) :
    |F n - partialValue F T n| ≤
    (1 + ∑ m ∈ Icc 1 B, (m.divisors.card : ℝ)) * (if T < n then 1 else 0) +
    ∑ m ∈ Ioc B T, (m.divisors.card : ℝ) * (if m ∣ n then 1 else 0) := by
  have hf : 0 ≤ ∑ m ∈ Ioc B T, (m.divisors.card : ℝ) * (if m ∣ n then 1 else 0) := by
    apply sum_nonneg
    intro m _
    split <;> simp
  by_cases ht : T < n
  · rw [if_pos ht, mul_one, add_assoc]
    refine (abs_sub _ _).trans (add_le_add (hF n hn) ?_)
    have hd : Disjoint (Icc 1 B) (Ioc B T) := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (not_lt.mpr (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
    have he : Icc 1 T = Icc 1 B ∪ Ioc B T := by
      ext i
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    unfold partialValue
    rw [he, sum_union hd]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro m _
      split
      · exact coefficient_bound hF m
      · simp
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro m _
      by_cases h : m ∣ n
      · simpa [h] using coefficient_bound hF m
      · simp [h]
  · rw [exact_before_cutoff F hn (not_lt.mp ht), if_neg ht, mul_zero, zero_add, sub_self, abs_zero]
    exact hf

/-- After averaging, pay the index tail once for all small divisors.
The larger divisors are charged only on multiples of each divisor. -/
theorem truncation_error {Ω : Type} (X : Finset Ω) (w : Ω → ℝ)
    (I : Ω → ℕ) (F : Ω → ℕ → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (hi : ∀ x ∈ X, 0 < I x) (hf : ∀ x ∈ X, ∀ e > 0, |F x e| ≤ 1)
    {T B : ℕ} (hb : B ≤ T) :
    |(∑ x ∈ X, w x * F x (I x)) -
      ∑ m ∈ Icc 1 T, ∑ x ∈ X, onEvent (m ∣ I x) (w x * coefficient (F x) m)| ≤
      (1 + ∑ m ∈ Icc 1 B, (m.divisors.card : ℝ)) * mass X w (fun x => T < I x) +
      ∑ m ∈ Ioc B T, (m.divisors.card : ℝ) * mass X w (fun x => m ∣ I x) := by
  have ht : (∑ m ∈ Icc 1 T, ∑ x ∈ X, onEvent (m ∣ I x) (w x * coefficient (F x) m)) =
      ∑ x ∈ X, w x * partialValue (F x) T (I x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [partialValue, mul_sum]
    apply sum_congr rfl
    intro m _
    by_cases h : m ∣ I x <;> simp [onEvent, h]
  rw [ht, ← sum_sub_distrib]
  unfold mass
  simp only [mul_sum]
  rw [sum_comm (s := Ioc B T), ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw x hx)]
  apply (mul_le_mul_of_nonneg_left (split_bound (hf x hx) hb (hi x hx)) (hw x hx)).trans
  rw [mul_add, mul_left_comm, mul_sum]
  apply add_le_add
  · by_cases h : T < I x <;> simp [onEvent, h]
  · apply sum_le_sum
    intro m _
    by_cases h : m ∣ I x <;> simp [onEvent, h, mul_comm]

#print axioms divisor_inversion
#print axioms coefficient_bound
#print axioms exact_before_cutoff
#print axioms truncation_error

end Zhou.Orders
