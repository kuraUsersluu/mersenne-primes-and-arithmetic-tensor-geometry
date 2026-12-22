import AnchorBinomial

/-!
# Entropy and the integer radius of a Hamming sphere

The parameter α is measured in bits. Real.binEntropy uses natural logarithms.
The two units of slack in αm > c + 2 pay for rounding the radius upwards.
-/

namespace BinaryAnchor

open Real

/-- Rounding ρm up preserves the gap needed in the average distance bound. -/
theorem rounded_radius {m c : ℕ} {ρ α : ℝ}
    (hp : 0 < ρ) (hr : ρ < 1/2) (ha : α = (1-2*ρ)^2 / 2)
    (hg : (c:ℝ) + 2 < α*m) :
    ∃ k : ℕ, 0 < k ∧ k < m ∧ ρ ≤ (k:ℝ)/m ∧ (k:ℝ)/m ≤ 1/2 ∧
      2*c*m + 4*k*(m-k) + m ≤ m*(m+1) := by
  have hm : 0 < (m:ℝ) := by
    by_contra! h
    have hm0 := le_antisymm h (Nat.cast_nonneg m)
    rw [hm0,mul_zero] at hg
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have hhalf : α ≤ 1/2-ρ := by
    rw [ha]
    nlinarith only [mul_pos hp (sub_pos.mpr hr)]
  have hgap := mul_le_mul_of_nonneg_right hhalf hm.le
  let k := ⌈ρ*(m:ℝ)⌉₊
  have hlo : ρ*(m:ℝ) ≤ k := Nat.le_ceil _
  have hhi : (k:ℝ) < ρ*m+1 := Nat.ceil_lt_add_one (by positivity)
  have hk : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hlo
  have hh : (k:ℝ) ≤ 1/2*(m:ℝ) := by
    linarith only [hhi,hgap,hg,Nat.cast_nonneg (α := ℝ) c]
  have hkm : k < m := by
    exact_mod_cast (show (k:ℝ) < (m:ℝ) by linarith only [hm,hh])
  refine ⟨k,by exact_mod_cast hk,hkm,(le_div_iff₀ hm).mpr hlo,(div_le_iff₀ hm).mpr hh,?_⟩
  have hsq : (ρ*(m:ℝ))^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ (by positivity) hlo 2
  have hb : 2*(c:ℝ)*m + 4*(k:ℝ)*(m-k) + m ≤ (m:ℝ)*(m+1) := by
    rw [ha] at hg
    linarith only [mul_lt_mul_of_pos_right hg hm, mul_lt_mul_of_pos_right hhi hm,hsq]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [Nat.cast_sub hkm.le]
  exact hb

/-- A sphere bound at codimension c yields a uniform finite estimate. -/
theorem entropy_bound {m c : ℕ} (hm : 0 < m) {ρ α : ℝ}
    (hp : 0 < ρ) (hr : ρ < 1/2) (ha : α = (1-2*ρ)^2 / 2)
    (he : binEntropy ρ = α * log 2)
    (hs : ∀ k : ℕ, k ≤ m → 2*c*m + 4*k*(m-k) + m ≤ m*(m+1) →
      m.choose k ≤ 2^c*(m+1)) :
    α*(m:ℝ) ≤ (c:ℝ) + 2*log ((m:ℝ)+1)/log 2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [← sub_le_iff_le_add', le_div_iff₀ h₂]
  by_cases hg : (c:ℝ)+2 < α*m
  · obtain ⟨k,hk,hkm,hlo,hhi,hgap⟩ := rounded_radius hp hr ha hg
    have hmono := binEntropy_strictMonoOn.monotoneOn
      (show ρ ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨hp.le,by simpa [one_div] using hr.le⟩)
      (show (k:ℝ)/m ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨hp.le.trans hlo,by simpa [one_div] using hhi⟩) hlo
    rw [he] at hmono
    have hx : (m.choose k:ℝ) ≤ (2:ℝ)^c*(m+1:ℝ) := by
      exact_mod_cast hs k hkm.le hgap
    have hv : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm.le
    have hlog := log_le_log hv hx
    rw [log_mul (by positivity) (by positivity), log_pow] at hlog
    linarith only [mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg m), volume hk hkm,hlog]
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ m+1 by linarith)
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hg) h₂.le,hl]

#print axioms rounded_radius
#print axioms entropy_bound

end BinaryAnchor
