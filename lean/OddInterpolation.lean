import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# A diagonal restriction from points on the projective line

Use the same substitution in the two inputs of field multiplication.
The finite points give evaluation maps. At infinity we take the coefficient
of degree n on each input and the coefficient of degree 2n on products.
The argument requires a power basis and works in every characteristic.
-/

namespace OddMultiplication

open Polynomial Finset

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- A generator of the field extension supplies a power basis. -/
theorem power_basis [FiniteDimensional K L]
    (h : ∃ θ : L, IntermediateField.adjoin K ({θ} : Set L) = ⊤) :
    Nonempty (PowerBasis K L) := by
  obtain ⟨θ, hθ⟩ := h
  let B := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K θ)
  exact ⟨B.map ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)⟩

/-- The generator of a power basis generates the field extension. -/
theorem simple_of_power_basis (B : PowerBasis K L) :
    ∃ θ : L, IntermediateField.adjoin K ({θ} : Set L) = ⊤ :=
  ⟨B.gen, IntermediateField.adjoin_eq_top_of_algebra K _ B.adjoin_gen_eq_top⟩

private theorem recover_polynomial (B : PowerBasis K L) :
    ∃ R : L →ₗ[K] K[X], ∀ p : K[X], p.natDegree < B.dim → R (aeval B.gen p) = p := by
  refine ⟨B.basis.constr K (fun i ↦ (X : K[X]) ^ (i : ℕ)), fun p hp ↦ ?_⟩
  rw [aeval_eq_sum_range' hp, map_sum]
  refine Eq.trans ?_ (p.as_sum_range_C_mul_X_pow' hp).symm
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [map_smul, ← Fin.val_mk hi, ← B.basis_eq_pow ⟨i, hi⟩,
    Module.Basis.constr_basis, smul_eq_C_mul]

/-- With n distinct affine points and the point at infinity, multiplication
in a simple extension of degree at least 2n + 1 gives a diagonal of size n + 1. -/
theorem lower (B : PowerBasis K L) {n : ℕ} (hd : 2 * n < Module.finrank K L)
    (ξ : Fin n ↪ K) :
    ∃ (x : Option (Fin n) → L) (D : Option (Fin n) → L →ₗ[K] K),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  rw [B.finrank] at hd
  have hξ : Set.InjOn ξ (↑(univ : Finset (Fin n))) := ξ.injective.injOn
  let P : Option (Fin n) → K[X] := fun
    | none => Lagrange.nodal univ ξ
    | some i => Lagrange.basis univ ξ i
  have hinf : (P none).natDegree = n := by
    change (Lagrange.nodal univ ξ).natDegree = n
    rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hfin (i : Fin n) : (P (some i)).natDegree < n := by
    change (Lagrange.basis univ ξ i).natDegree < n
    rw [Lagrange.natDegree_basis hξ (mem_univ i), card_univ, Fintype.card_fin]
    have := i.isLt
    omega
  have hdeg (i) : (P i).natDegree ≤ n := by
    cases i with
    | none => exact hinf.le
    | some i => exact (hfin i).le
  have hprod (i j) : (P i * P j).natDegree < B.dim := by
    rw [two_mul] at hd
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add (hdeg i) (hdeg j))) hd
  have htop (i) : (P i).coeff n = if i = none then 1 else 0 := by
    cases i with
    | none =>
      have hmon : (P none).Monic := Lagrange.nodal_monic
      simpa only [hinf, if_pos rfl] using hmon.coeff_natDegree
    | some i =>
      rw [if_neg (Option.some_ne_none _)]
      exact coeff_eq_zero_of_natDegree_lt (hfin i)
  have hnode (i) (k : Fin n) : (P i).eval (ξ k) = if i = some k then 1 else 0 := by
    cases i with
    | none =>
      rw [if_neg (Option.some_ne_none k).symm]
      exact Lagrange.eval_nodal_at_node (mem_univ k)
    | some i =>
      simp only [Option.some.injEq]
      split
      · subst i
        exact Lagrange.eval_basis_self hξ (mem_univ k)
      · exact Lagrange.eval_basis_of_ne ‹i ≠ k› (mem_univ k)
  let E : Option (Fin n) → K[X] →ₗ[K] K := fun
    | none => lcoeff K (2 * n)
    | some k => leval (ξ k)
  obtain ⟨R, hR⟩ := recover_polynomial B
  refine ⟨fun i ↦ aeval B.gen (P i), fun k ↦ (E k).comp R, fun i j k ↦ ?_⟩
  rw [LinearMap.comp_apply, ← map_mul, hR _ (hprod i j)]
  cases k with
  | none =>
    change (P i * P j).coeff (2 * n) = _
    rw [two_mul, coeff_mul_add_eq_of_natDegree_le (hdeg i) (hdeg j), htop, htop]
    by_cases hj : j = none <;> simp [hj]
  | some k =>
    change (P i * P j).eval (ξ k) = _
    rw [eval_mul, hnode, hnode]
    by_cases hj : j = some k <;> simp [hj]

#print axioms power_basis
#print axioms simple_of_power_basis
#print axioms lower

end OddMultiplication
