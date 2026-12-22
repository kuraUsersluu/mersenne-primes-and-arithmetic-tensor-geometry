import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear decoding on a space of products

Take the space of products as domain. A decoder must recover the values at
the labels from the value at one extension point. Its existence is exactly
a kernel inclusion. The last two bounds use the geometric estimate on
sections vanishing at the point and all the labels.
-/

namespace ProductSpaces

open Module LinearMap

variable {K U E D : Type} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup E] [Module K E]
  [AddCommGroup D] [Module K D]

theorem decoder_iff (P : U →ₗ[K] E) (B : U →ₗ[K] D) :
    (∃ f : E →ₗ[K] D, f.comp P = B) ↔ ker P ≤ ker B := by
  constructor
  · rintro ⟨f,rfl⟩ x hx
    rw [mem_ker,comp_apply,show P x = 0 from hx,map_zero]
  · intro h
    let g := ((ker P).liftQ B h).comp P.quotKerEquivRange.symm.toLinearMap
    obtain ⟨f,hf⟩ := g.exists_extend
    refine ⟨f, ?_⟩
    ext x
    have hh := LinearMap.congr_fun hf ⟨P x,mem_range_self P x⟩
    change f (P x) = (ker P).liftQ B h
      (P.quotKerEquivRange.symm ⟨P x,mem_range_self P x⟩) at hh
    rw [quotKerEquivRange_symm_apply_image] at hh
    exact hh

theorem injective_of_decoder (P : U →ₗ[K] E) (B : U →ₗ[K] D)
    (h : ∃ f : E →ₗ[K] D, f.comp P = B)
    (hz : ∀ u, P u = 0 → B u = 0 → u = 0) : Function.Injective P := by
  apply (injective_iff_map_eq_zero P).mpr
  intro x hx
  exact hz x hx ((decoder_iff P B).mp h hx)

theorem loss_of_noninjective [FiniteDimensional K U] [FiniteDimensional K E]
    (P : U →ₗ[K] E) (B : U →ₗ[K] D) (h : ∃ f : E →ₗ[K] D, f.comp P = B)
    (hn : ¬ Function.Injective P) {b d : ℕ}
    (hz : ker P ⊓ ker B ≠ ⊥ →
      finrank K ↥(ker P ⊓ ker B) + finrank K E + b ≤ d + 1) :
    finrank K U + b ≤ d + 1 := by
  have h₁ : ker P ⊓ ker B = ker P := inf_eq_left.mpr ((decoder_iff P B).mp h)
  rw [h₁] at hz
  have h₂ := hz (mt (ker_eq_bot.mp) hn)
  have h₃ := P.finrank_range_add_finrank_ker
  have h₄ := Submodule.finrank_le (range P)
  omega

theorem injective_above_excess [FiniteDimensional K U] [FiniteDimensional K E]
    (P : U →ₗ[K] E) (B : U →ₗ[K] D) (h : ∃ f : E →ₗ[K] D, f.comp P = B)
    {s t b d e γ : ℕ}
    (hz : ker P ⊓ ker B ≠ ⊥ →
      finrank K ↥(ker P ⊓ ker B) + finrank K E + b ≤ d + e + 1)
    (hd : d + 1 ≤ s + γ) (he : e + 1 ≤ t + γ)
    (hu : finrank K U + 1 = s + t + γ) (hb : γ < b) :
    Function.Injective P := by
  by_contra hn
  have := loss_of_noninjective P B h hn hz
  omega

#print axioms decoder_iff
#print axioms injective_of_decoder
#print axioms loss_of_noninjective
#print axioms injective_above_excess

end ProductSpaces
