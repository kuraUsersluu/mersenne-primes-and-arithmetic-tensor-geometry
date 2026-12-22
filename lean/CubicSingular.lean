import CubicEquation

/-!
# Lines through a singular point

Expanding at a singular point gives an identity in the two coordinate
differences. It proves uniqueness of the singular point over any field
and recovers every other affine point from its slope.
-/

namespace ProjectedCubic

variable {K : Type} [Field K] {γ ε δ ζ x y X Y : K}

/-- An affine point where both partial derivatives vanish. -/
def Singular {F : Type} [Field F] (γ ε δ ζ x y : F) : Prop :=
  Equation γ ε δ ζ x y ∧ 2 * y = γ * x + ε ∧
    γ * y + 3 * x ^ 2 + 2 * δ * x + ζ = 0

theorem singular_difference (hs : Singular γ ε δ ζ x y) (hp : Equation γ ε δ ζ X Y) :
    (Y - y) ^ 2 - γ * (X - x) * (Y - y) = (X - x) ^ 2 * (X + 2 * x + δ) := by
  obtain ⟨h, hy, hx⟩ := hs
  unfold Equation at h hp
  linear_combination hp - h - (Y - y) * hy + (X - x) * hx

theorem vertical (hs : Singular γ ε δ ζ x y) (hp : Equation γ ε δ ζ X Y)
    (he : X = x) : Y = y := by
  have h := singular_difference hs hp
  rw [he, sub_self, mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- Exchanging two singular points in the difference equation gives (X-x)³ = 0. -/
theorem singular_unique (hs : Singular γ ε δ ζ x y) (ht : Singular γ ε δ ζ X Y) :
    X = x ∧ Y = y := by
  have h : (X - x) ^ 3 = 0 := by
    linear_combination singular_difference hs ht.1 - singular_difference ht hs.1
  have he : X = x := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  exact ⟨he, vertical hs ht.1 he⟩

theorem slope_formula (hs : Singular γ ε δ ζ x y) (hp : Equation γ ε δ ζ X Y)
    (hne : X ≠ x) {m : K} (hm : (Y - y) / (X - x) = m) :
    X = m ^ 2 - γ * m - 2 * x - δ ∧ Y = y + m * (X - x) := by
  have h := (div_eq_iff (sub_ne_zero.mpr hne)).mp hm
  have hv := singular_difference hs hp
  rw [h] at hv
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    linear_combination -hv
  linear_combination h

/-- Each finite slope accounts for at most one further affine point. -/
theorem singular_bound [Fintype K] {I : Type} [Fintype I] (p : I ↪ K × K)
    (hp : ∀ i, Equation γ ε δ ζ (p i).1 (p i).2) (hs : Singular γ ε δ ζ x y) :
    Fintype.card I ≤ Fintype.card K + 1 := by
  classical
  let f (i : I) : Option K :=
    if (p i).1 = x then none else some (((p i).2 - y) / ((p i).1 - x))
  have hf : Function.Injective f := by
    intro i j hij
    apply p.injective
    by_cases hi : (p i).1 = x
    · have hj : (p j).1 = x := by simpa [f, hi] using hij
      exact Prod.ext (hi.trans hj.symm) ((vertical hs (hp i) hi).trans (vertical hs (hp j) hj).symm)
    by_cases hj : (p j).1 = x
    · simp [f, hi, hj] at hij
    have hm : ((p i).2 - y) / ((p i).1 - x) = ((p j).2 - y) / ((p j).1 - x) := by
      simpa [f, hi, hj] using hij
    obtain ⟨hx, hy⟩ := slope_formula hs (hp i) hi hm
    obtain ⟨hx', hy'⟩ := slope_formula hs (hp j) hj rfl
    have he := hx.trans hx'.symm
    exact Prod.ext he (hy.trans (by rw [he]; exact hy'.symm))
  simpa using Fintype.card_le_of_injective f hf

#print axioms singular_difference
#print axioms vertical
#print axioms singular_unique
#print axioms slope_formula
#print axioms singular_bound

end ProjectedCubic
