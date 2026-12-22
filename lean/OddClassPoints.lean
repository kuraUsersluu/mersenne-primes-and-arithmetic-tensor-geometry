import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation by products of linear factors

For the affine column i omit the factor X − ξᵢ. At infinity keep every
factor. These monic polynomials give the Lagrange numerators. The
normalization at a finite node is absorbed into the output functional.
-/

namespace OddMultiplication

open Polynomial Finset

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

private noncomputable def pointPoly (ξ : Fin n ↪ K) : Option (Fin n) → K[X]
  | none => Lagrange.nodal univ ξ
  | some i => Lagrange.nodal (univ.erase i) ξ

/-- The full product at infinity and each product with one factor omitted
at an affine node, evaluated at θ. -/
noncomputable def nodalColumn (θ : R) (ξ : Fin n ↪ K) (i : Option (Fin n)) : R :=
  aeval θ (pointPoly ξ i)

theorem nodalColumn_infinity (θ : R) (ξ : Fin n ↪ K) :
    nodalColumn θ ξ none = ∏ i, (θ - algebraMap K R (ξ i)) := by
  simp only [nodalColumn, pointPoly, Lagrange.nodal, map_prod, map_sub, aeval_X, aeval_C]

theorem nodalColumn_finite (θ : R) (ξ : Fin n ↪ K) (i : Fin n) :
    nodalColumn θ ξ i = ∏ j ∈ univ.erase i, (θ - algebraMap K R (ξ j)) := by
  simp only [nodalColumn, pointPoly, Lagrange.nodal, map_prod, map_sub, aeval_X, aeval_C]

theorem nodalColumn_mul (θ : R) (ξ : Fin n ↪ K) (i : Fin n) :
    nodalColumn θ ξ i * (θ - algebraMap K R (ξ i)) = nodalColumn θ ξ none := by
  rw [nodalColumn_finite, nodalColumn_infinity, mul_comm]
  exact mul_prod_erase _ (fun j => θ - algebraMap K R (ξ j)) (mem_univ i)

theorem nodalColumn_unit {θ : R} {ξ : Fin n ↪ K}
    (hu : ∀ i, IsUnit (θ - algebraMap K R (ξ i))) (i : Option (Fin n)) :
    IsUnit (nodalColumn θ ξ i) := by
  cases i with
  | none => rw [nodalColumn_infinity]; exact IsUnit.prod_univ_iff.mpr hu
  | some i => rw [nodalColumn_finite]; exact IsUnit.prod_iff.mpr (fun j _ => hu j)

private theorem recover (B : PowerBasis K R) :
    ∃ F : R →ₗ[K] K[X], ∀ p : K[X], p.natDegree < B.dim → F (aeval B.gen p) = p := by
  refine ⟨B.basis.constr K (fun i => (X : K[X]) ^ (i : ℕ)), fun p hp => ?_⟩
  rw [aeval_eq_sum_range' hp, map_sum]
  refine Eq.trans ?_ (p.as_sum_range_C_mul_X_pow' hp).symm
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [map_smul, ← Fin.val_mk hi, ← B.basis_eq_pow ⟨i,hi⟩,
    Module.Basis.constr_basis, smul_eq_C_mul]

private theorem poly_diagonal (ξ : Fin n ↪ K) :
    ∃ E : Option (Fin n) → K[X] →ₗ[K] K, ∀ i j,
      (pointPoly ξ i * pointPoly ξ j).natDegree ≤ 2 * n ∧
      ∀ k, E k (pointPoly ξ i * pointPoly ξ j) = if i = j ∧ j = k then 1 else 0 := by
  have hinf : (pointPoly ξ none).natDegree = n := by
    rw [pointPoly, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hfin (i : Fin n) : (pointPoly ξ i).natDegree < n := by
    rw [pointPoly, Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
    have := i.isLt
    omega
  have hdeg (i) : (pointPoly ξ i).natDegree ≤ n := by
    cases i with
    | none => exact hinf.le
    | some i => exact (hfin i).le
  have htop (i) : (pointPoly ξ i).coeff n = if i = none then 1 else 0 := by
    cases i with
    | none =>
      have hmon : (pointPoly ξ none).Monic := Lagrange.nodal_monic
      simpa only [hinf, if_pos rfl] using hmon.coeff_natDegree
    | some i =>
      rw [if_neg (Option.some_ne_none _)]
      exact coeff_eq_zero_of_natDegree_lt (hfin i)
  let s (k : Fin n) := (pointPoly ξ k).eval (ξ k)
  have hs (k : Fin n) : s k ≠ 0 := by
    unfold s
    rw [pointPoly]
    exact Lagrange.eval_nodal_not_at_node fun i hi =>
      ξ.injective.ne (mem_erase.mp hi).1.symm
  have hnode (i) (k : Fin n) :
      (pointPoly ξ i).eval (ξ k) = if i = some k then s k else 0 := by
    cases i with
    | none =>
      rw [if_neg (Option.some_ne_none k).symm, pointPoly]
      exact Lagrange.eval_nodal_at_node (mem_univ k)
    | some i =>
      by_cases he : i = k
      · subst i
        rw [if_pos rfl]
      · rw [if_neg (fun h => he (Option.some.inj h)), pointPoly]
        exact Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨Ne.symm he,mem_univ k⟩)
  let E : Option (Fin n) → K[X] →ₗ[K] K := fun
    | none => lcoeff K (2 * n)
    | some k => (s k * s k)⁻¹ • leval (ξ k)
  refine ⟨E,fun i j => ⟨?_,fun k => ?_⟩⟩
  · rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (hdeg i) (hdeg j))
  cases k with
  | none =>
    change (pointPoly ξ i * pointPoly ξ j).coeff (2 * n) = _
    rw [two_mul, coeff_mul_add_eq_of_natDegree_le (hdeg i) (hdeg j), htop, htop]
    by_cases hj : j = none <;> simp [hj]
  | some k =>
    change (s k * s k)⁻¹ * (pointPoly ξ i * pointPoly ξ j).eval (ξ k) = _
    rw [eval_mul, hnode, hnode]
    by_cases hj : j = some k
    · subst j
      rw [if_pos rfl]
      by_cases hi : i = some k
      · rw [if_pos hi, if_pos ⟨hi,rfl⟩, inv_mul_cancel₀ (mul_ne_zero (hs k) (hs k))]
      · rw [if_neg hi, zero_mul, mul_zero, if_neg (fun h => hi h.1)]
    · rw [if_neg hj, mul_zero, mul_zero, if_neg (fun h => hj h.2)]

/-- Interpolation in a monogenic commutative algebra. All product degrees
are strictly below the dimension. No separability or reducedness is needed. -/
theorem nodal_diagonal [FiniteDimensional K R] {θ : R}
    (hθ : Algebra.adjoin K ({θ} : Set R) = ⊤) (hd : 2 * n < Module.finrank K R)
    (ξ : Fin n ↪ K) :
    ∃ D : Option (Fin n) → R →ₗ[K] K, ∀ i j k,
      D k (nodalColumn θ ξ i * nodalColumn θ ξ j) = if i = j ∧ j = k then 1 else 0 := by
  let B := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite K θ) hθ
  rw [B.finrank] at hd
  obtain ⟨F,hF⟩ := recover B
  obtain ⟨E,hE⟩ := poly_diagonal ξ
  refine ⟨fun k => (E k).comp F,fun i j k => ?_⟩
  change E k (F (aeval B.gen (pointPoly ξ i) * aeval B.gen (pointPoly ξ j))) = _
  rw [← map_mul, hF _ (lt_of_le_of_lt (hE i j).1 hd)]
  exact (hE i j).2 k

#print axioms nodalColumn_infinity
#print axioms nodalColumn_finite
#print axioms nodalColumn_mul
#print axioms nodalColumn_unit
#print axioms nodal_diagonal

end OddMultiplication
