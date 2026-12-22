import OddClassNormal
import OddClassPoints

/-!
# Unit diagonals in odd-dimensional commutative algebras

A commutative algebra of dimension 2n + 1 admits a diagonal of size n + 1
with unit inputs precisely when it has a generator θ with n distinct
affine points at which its minimal polynomial does not vanish.
-/

namespace OddMultiplication

open Polynomial Module

/-- Both input lists consist of units. The parameter n counts the
indices other than the distinguished one. -/
def UnitAttains (K R : Type) [Field K] [CommRing R] [Algebra K R] (n : ℕ) : Prop :=
  ∃ (x y : Option (Fin n) → R) (D : Option (Fin n) → R →ₗ[K] K),
    (∀ i, IsUnit (x i)) ∧ (∀ i, IsUnit (y i)) ∧
    ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  [FiniteDimensional K R] {n : ℕ}

/-- If θ − t were a unit at a root t, one could remove the factor X − t
from the minimal polynomial without changing its vanishing at θ. -/
theorem unit_shift_iff (θ : R) (t : K) :
    IsUnit (θ - algebraMap K R t) ↔ (minpoly K θ).eval t ≠ 0 := by
  constructor
  · intro hu ht
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show IsRoot (minpoly K θ) t from ht)
    have hz : aeval θ p = 0 := by
      have h := minpoly.aeval K θ
      rw [hp, map_mul, map_sub, aeval_X, aeval_C] at h
      apply hu.mul_left_cancel
      rw [mul_zero]
      exact h
    obtain ⟨q,hq⟩ := minpoly.dvd K θ hz
    have he : (X - C t) * q = 1 := by
      apply mul_right_cancel₀ (minpoly.ne_zero (IsIntegral.of_finite K θ))
      rw [one_mul, mul_assoc, mul_comm q, ← hq]
      exact hp.symm
    have hh := congrArg (Polynomial.eval t) he
    simp at hh
  · intro ht
    obtain ⟨p,hp⟩ : X - C t ∣ minpoly K θ - C ((minpoly K θ).eval t) :=
      X_sub_C_dvd_sub_C_eval
    have he := congrArg (aeval θ) hp
    rw [map_sub, minpoly.aeval, aeval_C, zero_sub, map_mul, map_sub, aeval_X, aeval_C] at he
    apply isUnit_of_mul_isUnit_left (y := aeval θ p)
    rw [← he, ← map_neg]
    exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ht)).map (algebraMap K R)

/-- The two input lists can be chosen equal, even if the dimension is
larger than 2n + 1. -/
theorem unit_lower {θ : R} {ξ : Fin n ↪ K} (hd : 2 * n < finrank K R)
    (hθ : Algebra.adjoin K ({θ} : Set R) = ⊤)
    (hu : ∀ i, IsUnit (θ - algebraMap K R (ξ i))) :
    ∃ (x : Option (Fin n) → R) (D : Option (Fin n) → R →ₗ[K] K),
      (∀ i, IsUnit (x i)) ∧
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨D,h⟩ := nodal_diagonal hθ hd ξ
  exact ⟨nodalColumn θ ξ, D, nodalColumn_unit hu, h⟩

/-- One generator and n distinct unit shifts characterize attainment. -/
theorem unit_equality (hd : finrank K R = 2 * n + 1) :
    UnitAttains K R n ↔ ∃ (θ : R) (ξ : Fin n ↪ K),
      Algebra.adjoin K ({θ} : Set R) = ⊤ ∧ ∀ i, IsUnit (θ - algebraMap K R (ξ i)) := by
  constructor
  · rintro ⟨x,y,D,hx,hy,h⟩
    obtain ⟨A,hA⟩ := normalize_units h hx (hy none)
    obtain ⟨θ,ξ,c,hθ,he⟩ := A.unit_parameters hd hA
    exact ⟨θ,ξ,hθ,fun i => (he i).1⟩
  · rintro ⟨θ,ξ,hθ,hu⟩
    obtain ⟨x,D,hx,h⟩ := unit_lower (by omega) hθ hu
    exact ⟨x,x,D,hx,hx,h⟩

/-- Equivalent criterion in terms of the roots of the minimal polynomial. -/
theorem unit_equality_minpoly (hd : finrank K R = 2 * n + 1) :
    UnitAttains K R n ↔ ∃ (θ : R) (ξ : Fin n ↪ K),
      Algebra.adjoin K ({θ} : Set R) = ⊤ ∧ ∀ i, (minpoly K θ).eval (ξ i) ≠ 0 := by
  simp only [unit_equality hd, unit_shift_iff]

#print axioms unit_shift_iff
#print axioms unit_lower
#print axioms unit_equality
#print axioms unit_equality_minpoly

end OddMultiplication
