import OddProducts

/-!
# Distinct points of the ground field

For a fixed index j, choose θ with xⱼ θ = 1. Every other product relation
xᵢ xⱼ = a xᵢ + b xⱼ gives xᵢ (θ - 1/a) = -b/a. The index j
corresponds to the point 0. The normalized unit represents infinity.
We prove injectivity before projecting to any one field factor.
-/

namespace OddMultiplication.Normalized

open Module

section Algebra

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]
  [FiniteDimensional K L] {n : ℕ}
  (A : Normalized K L n) (hd : finrank K L = 2*n + 1)
  (hx : ∀ i : Fin n, IsUnit (A.x i))

include hd hx

private theorem reciprocal_units (j : Fin n) {θ : L} (hθ : A.x j * θ = 1) (i : Fin n) :
    ∃ t c : K, c ≠ 0 ∧ A.x i * (θ - algebraMap K L t) = algebraMap K L c := by
  by_cases h : i = j
  · subst i
    exact ⟨0,1,one_ne_zero,by simp [hθ]⟩
  obtain ⟨a,b,ha,hb,he⟩ := A.product_units hd (hx i) (hx j) h
  refine ⟨a⁻¹,-(a⁻¹ * b),neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb),?_⟩
  have h1 : A.x i = (a • A.x i) * θ + algebraMap K L b := by
    have hm := congrArg (fun z => z * θ) he
    dsimp only at hm
    rw [mul_assoc, hθ, mul_one, add_mul, smul_mul_assoc b,
      hθ, Algebra.smul_def b, mul_one] at hm
    exact hm
  have h₂ := congrArg (fun z : L => a⁻¹ • z) h1
  dsimp only at h₂
  rw [smul_add, ← smul_mul_assoc, inv_smul_smul₀ ha, Algebra.smul_def,
    Algebra.smul_def] at h₂
  rw [mul_sub, mul_comm (A.x i) (algebraMap K L a⁻¹), h₂, sub_add_cancel_left,
    map_neg, map_mul]

theorem directions_units (j : Fin n) {θ : L} (hθ : A.x j * θ = 1) :
    ∃ (ξ : Fin n ↪ K) (c : Fin n → K), (∀ i, c i ≠ 0) ∧
      ∀ i : Fin n, A.x i * (θ - algebraMap K L (ξ i)) = algebraMap K L (c i) := by
  choose t c hc he using A.reciprocal_units hd hx j hθ
  have ht : Function.Injective t := by
    intro i k hik
    by_contra hn
    apply A.independent (i := some i) (j := some k) (by simp [hn]) (c i / c k)
    have hu : IsUnit (A.x k * (θ - algebraMap K L (t k))) := by
      rw [he k]
      exact (isUnit_iff_ne_zero.mpr (hc k)).map (algebraMap K L)
    apply (isUnit_of_mul_isUnit_right hu).mul_right_cancel
    rw [← hik, he i, smul_mul_assoc, hik, he k, Algebra.smul_def, ← map_mul,
      div_mul_cancel₀ _ (hc k)]
  exact ⟨⟨t,ht⟩,c,hc,he⟩

end Algebra

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] {n : ℕ}
  (A : Normalized K L n) (hd : finrank K L = 2*n + 1)

include hd in
theorem directions (j : Fin n) :
    ∃ (ξ : Fin n ↪ K) (c : Fin n → K), (∀ i, c i ≠ 0) ∧
      ∀ i : Fin n, A.x i = algebraMap K L (c i) / ((A.x j)⁻¹ - algebraMap K L (ξ i)) := by
  obtain ⟨ξ,c,hc,he⟩ := A.directions_units hd
    (fun i => isUnit_iff_ne_zero.mpr (A.x_ne i)) j (mul_inv_cancel₀ (A.x_ne j))
  refine ⟨ξ,c,hc,fun i => ?_⟩
  have hn : (A.x j)⁻¹ - algebraMap K L (ξ i) ≠ 0 := by
    intro h0
    have hh := he i
    rw [h0,mul_zero] at hh
    exact hc i ((algebraMap K L).injective (hh.symm.trans (map_zero _).symm))
  exact (eq_div_iff hn).mpr (he i)

#print axioms directions_units
#print axioms directions

end OddMultiplication.Normalized
