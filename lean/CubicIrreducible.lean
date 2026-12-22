import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Irreducibility after extending the coefficient field

Write the affine equation as a monic quadratic in the outer variable Y
over K[X]. A factorization gives a polynomial root, whose degree is
incompatible with the cubic term. K may itself be an algebraic closure.
-/

namespace ProjectedCubic

open Polynomial

variable {K : Type} [Field K]

theorem no_polynomial_root (γ ε δ ζ : K) (y : K[X]) :
    y ^ 2 - (C γ * X + C ε) * y ≠ X ^ 3 + C δ * X ^ 2 + C ζ * X := by
  have hl : (C γ * X + C ε).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by simp)
  have hd : (C δ * X ^ 2).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have hz : (C ζ * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hh : (X ^ 3 + C δ * X ^ 2 + C ζ * X).natDegree = 3 := by
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt (by omega)
  have hm : ((C γ * X + C ε) * y).natDegree ≤ 1 + y.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right hl _)
  intro he
  rw [← he] at hh
  by_cases hy : y.natDegree ≤ 1
  · have h := natDegree_sub_le (y ^ 2) ((C γ * X + C ε) * y)
    rw [hh, natDegree_pow] at h
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow] at hh
  · omega
  rw [natDegree_pow]
  omega

/-- The outer indeterminate is Y and the coefficient ring is K[X]. -/
noncomputable def affinePolynomial (γ ε δ ζ : K) : K[X][X] :=
  X ^ 2 - (C (C γ * X + C ε) * X + C (X ^ 3 + C δ * X ^ 2 + C ζ * X))

theorem irreducible_affine (γ ε δ ζ : K) : Irreducible (affinePolynomial γ ε δ ζ) := by
  let p := C γ * X + C ε
  let q := X ^ 3 + C δ * X ^ 2 + C ζ * X
  have hl : (C p * X + C q).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by simp)
  have hdeg : (C p * X + C q).natDegree < (X ^ 2 : K[X][X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt hl (by decide)
  have hm : (affinePolynomial γ ε δ ζ).Monic := by
    apply monic_X_pow_sub
    simpa only [degree_X_pow] using degree_lt_degree hdeg
  have hn : (affinePolynomial γ ε δ ζ).natDegree = 2 :=
    (natDegree_sub_eq_left_of_natDegree_lt hdeg).trans (natDegree_X_pow 2)
  by_contra h
  obtain ⟨a, b, ha, hb⟩ := (hm.not_irreducible_iff_exists_add_mul_eq_coeff hn).mp h
  simp only [affinePolynomial, coeff_sub, coeff_add, coeff_C_mul_X, coeff_X_pow, coeff_C] at ha hb
  norm_num at ha hb
  apply no_polynomial_root γ ε δ ζ (-a)
  linear_combination ha - a * hb

#print axioms no_polynomial_root
#print axioms irreducible_affine

end ProjectedCubic
