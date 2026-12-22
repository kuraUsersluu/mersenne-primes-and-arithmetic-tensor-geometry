import CubicRegular
import CubicSingular
import CubicPoints
import Mathlib.Algebra.CharP.Two

/-!
# Simplicity over an infinite base field

At a singular extension-field point with nonconstant first coordinate,
either the second coordinate is linear in the first or both coordinates
have square in the base field. The latter bounds the degree by four.
Five independent projected vectors exclude this possibility.
-/

namespace ProjectedCubic

open Polynomial IntermediateField Module

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  {γ ε δ ζ : K} {T R : L} {u : I → L} {A : I → I → K}

/-- The singular equations in characteristic two force two scalar squares. -/
theorem singular_two [CharP L 2] (hT : ∀ c : K, T - algebraMap K L c ≠ 0)
    (hs : Singular (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
      (algebraMap K L ζ) T R) :
    γ = 0 ∧ ε = 0 ∧ T ^ 2 = algebraMap K L ζ ∧ R ^ 2 = algebraMap K L (δ * ζ) := by
  obtain ⟨hp, hy, hx⟩ := hs
  rw [CharTwo.two_eq_zero, zero_mul] at hy
  have hg : γ = 0 := by
    by_contra hg
    apply hT (-ε / γ)
    rw [sub_eq_zero, map_div₀, map_neg]
    apply (eq_div_iff ((map_ne_zero (algebraMap K L)).mpr hg)).mpr
    linear_combination -hy
  rw [hg, map_zero, zero_mul, zero_add] at hy
  have he : ε = 0 := (algebraMap K L).injective (by rw [map_zero]; exact hy.symm)
  rw [hg, map_zero] at hx
  have ht : T ^ 2 = algebraMap K L ζ := by grind
  unfold Equation at hp
  rw [hg, he, map_zero] at hp
  refine ⟨hg, he, ht, ?_⟩
  rw [map_mul]
  grind

variable [FiniteDimensional K L]

private theorem quadratic_degree {a : L} {c : K} (h : a ^ 2 = algebraMap K L c) :
    finrank K (adjoin K ({a} : Set L)) ≤ 2 := by
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K a)]
  have hv : aeval a (X ^ 2 - C c) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C, h, sub_self]
  exact (natDegree_le_of_dvd (minpoly.dvd K a hv) (X_pow_sub_C_ne_zero (by decide) c)).trans_eq
    natDegree_X_pow_sub_C

theorem degree_of_two_squares {v w : K} (hg : adjoin K ({T, R} : Set L) = ⊤)
    (ht : T ^ 2 = algebraMap K L v) (hr : R ^ 2 = algebraMap K L w) :
    finrank K L ≤ 4 := by
  let M := adjoin K ({T} : Set L)
  have he : adjoin M ({R} : Set L) = ⊤ := by
    apply restrictScalars_injective K
    rw [restrictScalars_top, ← hg]
    exact adjoin_simple_adjoin_simple K T R
  have hr' : R ^ 2 = algebraMap M L (algebraMap K M w) := by
    rw [← IsScalarTower.algebraMap_apply K M L, hr]
  have h₂ := quadratic_degree hr'
  rw [he, IntermediateField.finrank_top'] at h₂
  rw [← finrank_mul_finrank K M L]
  exact Nat.mul_le_mul (quadratic_degree ht) h₂

variable [Infinite K]

theorem primitive_or_degree_four (hT : ∀ c : K, T - algebraMap K L c ≠ 0)
    (hg : adjoin K ({T, R} : Set L) = ⊤)
    (hp : Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
      (algebraMap K L ζ) T R) :
    (∃ c : K, adjoin K ({T + c • R} : Set L) = ⊤) ∨ finrank K L ≤ 4 := by
  by_cases h : 2 * R ≠ algebraMap K L γ * T + algebraMap K L ε ∨
      algebraMap K L γ * R + 3 * T ^ 2 + 2 * algebraMap K L δ * T + algebraMap K L ζ ≠ 0
  · exact Or.inl (primitive_at_regular hg hp h)
  push Not at h
  obtain ⟨hy, hx⟩ := h
  by_cases h2 : (2 : L) = 0
  · letI : CharP L 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨_, _, ht, hr⟩ := singular_two hT (γ := γ) (ε := ε) (δ := δ) (ζ := ζ)
      (R := R) ⟨hp, hy, hx⟩
    exact Or.inr (degree_of_two_squares hg ht hr)
  left
  refine ⟨0, ?_⟩
  rw [zero_smul, add_zero]
  let M := adjoin K ({T} : Set L)
  have ht : T ∈ M := mem_adjoin_simple_self K _
  have hr : R ∈ M := by
    have he : R = (algebraMap K L γ * T + algebraMap K L ε) / 2 := by
      apply (eq_div_iff h2).mpr
      rw [mul_comm, hy]
    rw [he]
    exact M.div_mem (M.add_mem (M.mul_mem (M.algebraMap_mem _) ht) (M.algebraMap_mem _))
      (by simp)
  apply top_unique
  rw [← hg]
  exact adjoin_le_iff.mpr (Set.insert_subset ht (Set.singleton_subset_iff.mpr hr))

/-- Simplicity after projection in the nonscalar case. -/
theorem infinite_simple [Fintype I] (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A)
    (hg : adjoin K (insert T (Set.range u)) = ⊤) :
    ∃ θ : L, adjoin K ({θ} : Set L) = ⊤ := by
  obtain ⟨R, γ, ε, δ, ζ, _, he, hc, _, _⟩ := projected_cubic hn hi hp
  rcases primitive_or_degree_four (nonscalar hi) (he.symm.trans hg) hc with ⟨c, h⟩ | h
  · exact ⟨T + c • R, h⟩
  have hdim := hi.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_option] at hdim
  omega

#print axioms singular_two
#print axioms degree_of_two_squares
#print axioms primitive_or_degree_four
#print axioms infinite_simple

end ProjectedCubic
