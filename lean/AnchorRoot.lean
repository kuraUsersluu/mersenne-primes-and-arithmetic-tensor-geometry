import AnchorBinomial

/-!
# The intersection of the two rate bounds

Mathlib measures entropy in natural logarithms. The factor log 2 converts
the quadratic bound, measured in bits, to the same units.
-/

namespace BinaryAnchor

open Real Set

theorem entropy_root :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ binEntropy ρ = (1 - 2*ρ)^2 / 2 * log 2 := by
  let f (x : ℝ) := binEntropy x - (1 - 2*x)^2 / 2 * log 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hcont : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < 0 := by
    unfold f
    rw [binEntropy_zero]
    linarith
  have h1 : 0 < f (1/2) := by
    unfold f
    rw [show binEntropy (1/2) = log 2 by rw [one_div, binEntropy_two_inv]]
    linarith
  obtain ⟨ρ,hρ,hf⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1/2)
    hcont.continuousOn (show (0:ℝ) ∈ Ioo (f 0) (f (1/2)) from ⟨h0,h1⟩)
  have hmono : StrictMonoOn f (Icc 0 (1/2)) := by
    intro x hx y hy hxy
    have h₁ := binEntropy_strictMonoOn (a := x) (b := y)
      (by rw [← one_div]; exact hx) (by rw [← one_div]; exact hy) hxy
    have h₂ : (1 - 2*y)^2 ≤ (1 - 2*x)^2 :=
      pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) 2
    have h₃ := mul_le_mul_of_nonneg_right h₂ hlog.le
    unfold f
    linarith only [h₁,h₃]
  refine ⟨ρ,⟨hρ.1,hρ.2,sub_eq_zero.mp hf⟩,?_⟩
  rintro x ⟨hx₀,hx₁,he⟩
  exact hmono.injOn (show x ∈ Icc 0 (1/2) from ⟨hx₀.le,hx₁.le⟩)
    ⟨hρ.1.le,hρ.2.le⟩ ((sub_eq_zero.mpr he).trans hf.symm)

#print axioms entropy_root

end BinaryAnchor
