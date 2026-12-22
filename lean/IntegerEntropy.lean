import AdaptiveEntropy

/-!
An elementary finite version of the integer entropy bound in the recovery
paper. A telescoping majorant on each side of the mean replaces the
Gaussian integral. The constants inside the logarithm are weaker, while
the coefficient of log variance remains one half.
-/
noncomputable section
namespace Zhou.Adaptive
open Finset Real
open scoped Classical
variable {A : Type}

/-- The supporting line to the logarithm, summed with nonnegative weights.
The weights need not be normalized. -/
theorem weighted_log (s : Finset A) (p x : A → ℝ) (t : ℝ)
    (ht : 0 < t) (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 < x i)
    (h : (∑ i ∈ s, p i * x i) ≤ (∑ i ∈ s, p i) * t) :
    (∑ i ∈ s, p i * log (x i)) ≤ (∑ i ∈ s, p i) * log t := by
  calc
    _ ≤ ∑ i ∈ s, (p i * log t + (p i * x i - p i * t) * t⁻¹) := by
      apply sum_le_sum
      intro i hi
      have hl := log_le_sub_one_of_pos (div_pos (hx i hi) ht)
      rw [log_div (hx i hi).ne' ht.ne', div_eq_mul_inv] at hl
      have h1 := mul_le_mul_of_nonneg_left hl (hp i hi)
      have h2 : p i * t * t⁻¹ = p i := by rw [mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]
      rw [sub_mul, h2]
      linarith
    _ ≤ _ := by
      simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (inv_pos.mpr ht).le)

namespace IntegerEntropy

/-- Successive arguments are at least one apart. The terms are the
differences of 1/x and 1/(x+1). -/
private theorem tail (s : Finset A) (x : A → ℝ) (r : ℝ)
    (hr : 0 < r) (h : ∀ i ∈ s, r ≤ x i)
    (gap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≤ x j → x i + 1 ≤ x j) :
    (∑ i ∈ s, 1 / (x i * (x i + 1))) ≤ 1 / r := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · rw [hs, sum_empty]
      positivity
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image x hs
    have hx := hr.trans_le (h i hi)
    have hx' : 0 < x i + 1 := by positivity
    have bound := ih (s.erase i) (erase_ssubset hi) (x i+1) hx' (by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact gap i hi j hj (Ne.symm hne) (hmin j hj)) (by
      intro a ha b hb
      exact gap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    rw [← sum_erase_add s _ hi]
    calc
      _ ≤ 1/(x i+1) + 1/(x i*(x i+1)) := add_le_add_left bound _
      _ = 1/x i := by field_simp
      _ ≤ 1/r := one_div_le_one_div_of_le hr (h i hi)

def denominator (r μ : ℝ) (a : ℕ) :=
  (r + |(a:ℝ)-μ|) * (r + |(a:ℝ)-μ| + 1)

theorem normalizer (s : Finset A) (y : A → ℕ) (r μ : ℝ)
    (hr : 0 < r) (hinj : Set.InjOn y s) :
    (∑ i ∈ s, 1 / denominator r μ (y i)) ≤ 2/r := by
  let x (i : A) := r + |(y i:ℝ)-μ|
  have low (i : A) : r ≤ x i := le_add_of_nonneg_right (abs_nonneg _)
  rw [← sum_filter_add_sum_filter_not s (fun i => μ ≤ (y i:ℝ))]
  have left : (∑ i ∈ s with μ ≤ (y i:ℝ), 1 / denominator r μ (y i)) ≤ 1/r := by
    apply tail _ x r hr (fun i _ => low i)
    intro i hi j hj hne
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    unfold x
    rw [abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (sub_nonneg.mpr hv)]
    intro h
    have hle : y i ≤ y j := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
    have hlt : y i+1 ≤ y j := Nat.succ_le_of_lt (lt_of_le_of_ne hle
      (fun he => hne (hinj hi hj he)))
    have hh : (y i:ℝ)+1 ≤ y j := by exact_mod_cast hlt
    linarith
  have right : (∑ i ∈ s with ¬μ ≤ (y i:ℝ), 1 / denominator r μ (y i)) ≤ 1/r := by
    apply tail _ x r hr (fun i _ => low i)
    intro i hi j hj hne
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    unfold x
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hu)),abs_of_neg (sub_neg.mpr (lt_of_not_ge hv))]
    intro h
    have hle : y j ≤ y i := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
    have hlt : y j+1 ≤ y i := Nat.succ_le_of_lt (lt_of_le_of_ne hle
      (fun he => hne (hinj hi hj he.symm)))
    have hh : (y j:ℝ)+1 ≤ y i := by exact_mod_cast hlt
    linarith
  exact (add_le_add left right).trans (by rw [← add_div]; norm_num)

private theorem first_moment (s : Finset A) (p : A → ℝ) (y : A → ℕ) (r μ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (h : r^2 = (∑ i ∈ s, p i * ((y i:ℝ)-μ)^2) + 1) :
    (∑ i ∈ s, p i * denominator r μ (y i)) ≤ 6*r^2 := by
  calc
    _ ≤ ∑ i ∈ s, p i * (3*r^2 + 3*((y i:ℝ)-μ)^2 + 1) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      unfold denominator
      have ha := sq_abs ((y i:ℝ)-μ)
      nlinarith only [ha, sq_nonneg (r - |(y i:ℝ)-μ|),
        sq_nonneg (r-1), sq_nonneg (|(y i:ℝ)-μ|-1), sq_nonneg r,
        sq_nonneg (|(y i:ℝ)-μ|)]
    _ ≤ _ := by
      simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hs, one_mul]
      simp_rw [mul_left_comm (p _) 3, ← mul_sum]
      linarith

/-- Valid for any specified center μ. Taking the mean gives the variance. -/
theorem bound (s : Finset A) (p : A → ℝ) (y : A → ℕ) (μ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hinj : Set.InjOn y s) :
    -(∑ i ∈ s, p i * log (p i)) ≤
      log (144 * ((∑ i ∈ s, p i * ((y i:ℝ)-μ)^2) + 1)) / 2 := by
  let v := ∑ i ∈ s, p i * ((y i:ℝ)-μ)^2
  have hv : 0 ≤ v := sum_nonneg (fun i hi => mul_nonneg (hp _ hi) (sq_nonneg _))
  let r := √(v+1)
  have hr : 0 < r := sqrt_pos.mpr (by linarith)
  have hsq : r^2 = v+1 := sq_sqrt (by linarith)
  let d (i : A) := denominator r μ (y i)
  let q (i : A) := (r/2) * (1 / d i)
  have hd (i : A) : 0 < d i := by unfold d denominator; positivity
  have hq (i : A) : 0 < q i := mul_pos (by positivity) (one_div_pos.mpr (hd _))
  have hq1 : (∑ i ∈ s, q i) ≤ 1 := by
    unfold q d
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (normalizer s y r μ hr hinj) (by positivity : 0 ≤ r/2)).trans
    exact le_of_eq (by field_simp)
  have hl := weighted_log s p d (6*r^2) (by positivity) hp (fun i _ => hd i) (by
    rw [hs, one_mul]
    exact first_moment s p y r μ hp hs hsq)
  rw [hs, one_mul] at hl
  have hcomp : (∑ i ∈ s, -(p i * log (p i))) ≤
      ∑ i ∈ s, (p i * log (d i) - p i * log (r/2) + q i - p i) := by
    apply sum_le_sum
    intro i hi
    have h1 := entropy_gap (p i) (q i) (hp _ hi) (hq i).le (fun h => ((hq i).ne' h).elim)
    have he : log (q i) = log (r/2) - log (d i) := by
      rw [show q i = r/2 / d i by unfold q; ring, log_div (by positivity) (hd i).ne']
    rw [he] at h1
    nlinarith only [h1,sq_nonneg (√(p i)-√(q i))]
  simp only [sum_neg_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, one_mul] at hcomp
  have hlog : log (6*r^2) - log (r/2) = log (144*(v+1)) / 2 := by
    rw [← log_div (by positivity) (by positivity), ← log_sqrt (by positivity),
      show 144*(v+1) = (12*r)^2 by rw [← hsq]; ring, sqrt_sq (by positivity)]
    congr 1
    field_simp
    ring
  change _ ≤ log (144*(v+1))/2
  linarith

end IntegerEntropy
#print axioms weighted_log
#print axioms IntegerEntropy.normalizer
#print axioms IntegerEntropy.bound
end Zhou.Adaptive
