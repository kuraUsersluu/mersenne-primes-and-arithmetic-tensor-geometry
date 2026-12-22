import CubicPrimitive
import CubicEquation

/-!
# A nonzero partial derivative gives a primitive linear combination

On the line X = z - c Y the derivative at (x,y) is F_Y - c F_X.
Whenever this value is nonzero, y is separable over the field of
coefficients of the line. Two different directions cannot both fail
unless the point is singular.
-/

namespace ProjectedCubic

open Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {x y : L} {γ ε δ ζ : K}

theorem separable_at_root (p : K[X]) (hp : aeval y p = 0)
    (hd : aeval y (derivative p) ≠ 0) : IsSeparable K y := by
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible (IsIntegral.of_finite K y))).mpr
  intro he
  obtain ⟨q, hq⟩ := minpoly.dvd K y hp
  apply hd
  rw [hq, derivative_mul, he, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

theorem separable_on_line (c z : K)
    (hz : algebraMap K L z = x + algebraMap K L c * y)
    (hp : Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
      (algebraMap K L ζ) x y)
    (h : 2 * y - (algebraMap K L γ * x + algebraMap K L ε) +
      algebraMap K L c * (algebraMap K L γ * y + 3 * x ^ 2 +
        2 * algebraMap K L δ * x + algebraMap K L ζ) ≠ 0) :
    IsSeparable K y := by
  let t : K[X] := C z - C c * X
  let p : K[X] := X ^ 2 - (C γ * t + C ε) * X - (t ^ 3 + C δ * t ^ 2 + C ζ * t)
  have ht : aeval y t = x := by simp [t, hz]
  have hdt : aeval y (derivative t) = -(algebraMap K L c) := by simp [t]
  apply separable_at_root p
  · simp only [p, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, ht]
    exact sub_eq_zero.mpr hp
  · have hd : aeval y (derivative p) =
        2 * y - (algebraMap K L γ * x + algebraMap K L ε) +
        algebraMap K L c * (algebraMap K L γ * y + 3 * x ^ 2 +
          2 * algebraMap K L δ * x + algebraMap K L ζ) := by
      simp only [p, map_sub, map_add, derivative_mul, derivative_pow, derivative_C,
        derivative_X, map_mul, map_pow, map_zero, map_one, aeval_X, aeval_C, ht, hdt,
        map_natCast]
      ring
    rwa [hd]

private theorem separable_direction (c : K)
    (hp : Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
      (algebraMap K L ζ) x y)
    (h : 2 * y - (algebraMap K L γ * x + algebraMap K L ε) +
      algebraMap K L c * (algebraMap K L γ * y + 3 * x ^ 2 +
        2 * algebraMap K L δ * x + algebraMap K L ζ) ≠ 0) :
    IsSeparable (adjoin K ({x + c • y} : Set L)) y := by
  let M := adjoin K ({x + c • y} : Set L)
  let z : M := ⟨_, mem_adjoin_simple_self K (x + c • y)⟩
  apply separable_on_line (x := x) (γ := algebraMap K M γ) (ε := algebraMap K M ε)
    (δ := algebraMap K M δ) (ζ := algebraMap K M ζ) (algebraMap K M c) z
  · change x + c • y = _
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply K M L]
  · simpa only [← IsScalarTower.algebraMap_apply K M L] using hp
  · simpa only [← IsScalarTower.algebraMap_apply K M L] using h

theorem primitive_at_regular [Infinite K]
    (hg : adjoin K ({x, y} : Set L) = ⊤)
    (hp : Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
      (algebraMap K L ζ) x y)
    (hr : 2 * y ≠ algebraMap K L γ * x + algebraMap K L ε ∨
      algebraMap K L γ * y + 3 * x ^ 2 + 2 * algebraMap K L δ * x + algebraMap K L ζ ≠ 0) :
    ∃ c : K, adjoin K ({x + c • y} : Set L) = ⊤ := by
  apply primitive_direction hg
  intro c d hcd
  let U := 2 * y - (algebraMap K L γ * x + algebraMap K L ε)
  let V := algebraMap K L γ * y + 3 * x ^ 2 + 2 * algebraMap K L δ * x + algebraMap K L ζ
  by_cases hc : U + algebraMap K L c * V = 0
  · right
    apply separable_direction d hp
    intro hd
    change U + algebraMap K L d * V = 0 at hd
    have he : (algebraMap K L c - algebraMap K L d) * V = 0 := by linear_combination hc - hd
    have hv : V = 0 := (mul_eq_zero.mp he).resolve_left
      (sub_ne_zero.mpr ((algebraMap K L).injective.ne hcd))
    rw [hv, mul_zero, add_zero] at hc
    exact (hr.resolve_right (not_not.mpr hv)) (sub_eq_zero.mp hc)
  exact Or.inl (separable_direction c hp hc)

#print axioms separable_at_root
#print axioms separable_on_line
#print axioms primitive_at_regular

end ProjectedCubic
