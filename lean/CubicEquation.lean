import CubicCoefficients

/-!
# The cubic obtained from the projected columns

Eliminating one column gives an equation at (T,R). The nonzero coefficient
T forces the last parameter to be the same for every column. This also puts
the corresponding base-field points on a single cubic.
-/

namespace ProjectedCubic

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  {T R : L} {u : I → L} {A : I → I → K} {α β : I → K} {γ ε δ ζ : K}

/-- The affine equation in the base field or any extension. -/
def Equation {F : Type} [Field F] (γ ε δ ζ x y : F) : Prop :=
  y ^ 2 - (γ * x + ε) * y = x ^ 3 + δ * x ^ 2 + ζ * x

/-- Eliminate a single column by multiplying the identity for R v by T - a. -/
theorem eliminate {a b : K} {v : L}
    (ht : T * v = R + a • v + b • T)
    (hr : R * v = T ^ 2 + (γ + b) • R + (a * (γ + b) + ε) • v + (a + δ) • T) :
    Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
      (algebraMap K L (b * (a * (γ + b) + ε) - a * (a + δ))) T R := by
  unfold Equation
  simp only [Algebra.smul_def, map_mul, map_sub, map_add] at ht hr ⊢
  linear_combination
    (T - algebraMap K L a) * hr +
    (algebraMap K L a * (algebraMap K L γ + algebraMap K L b) + algebraMap K L ε - R) * ht

theorem base_point {a b : K}
    (hz : ζ = b * (a * (γ + b) + ε) - a * (a + δ)) :
    Equation γ ε δ ζ a (-(a * b)) := by
  unfold Equation
  rw [hz]
  ring

variable [Fintype I]

/-- From the products alone, recover the linear formulas, the common cubic
through (T,R) and its base-field points (αᵢ, -αᵢ βᵢ). -/
theorem cubic_from_products (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A) :
    ∃ (R : L) (α β : I → K) (γ ε δ ζ : K),
      (∀ i, T * u i = R + α i • u i + β i • T) ∧
      (∀ i j, i ≠ j → A i j + A j i = γ + β i + β j) ∧
      (∀ i, ζ = β i * (α i * (γ + β i) + ε) - α i * (α i + δ)) ∧
      Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
        (algebraMap K L ζ) T R ∧
      ∀ i, Equation γ ε δ ζ (α i) (-(α i * β i)) := by
  obtain ⟨R, α, β, γ, ht, hs⟩ := linear_products hn hi hp
  obtain ⟨ε, δ, hr⟩ := recover_coefficients hn hi hp ht hs
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hc (i : I) := eliminate (ht i) (hr i)
  obtain ⟨t, htT, _, _⟩ := read_T hi
  let ζ := β a * (α a * (γ + β a) + ε) - α a * (α a + δ)
  have hz (i : I) : ζ = β i * (α i * (γ + β i) + ε) - α i * (α i + δ) := by
    have he : ζ • T = (β i * (α i * (γ + β i) + ε) - α i * (α i + δ)) • T := by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact add_left_cancel (Eq.trans (Eq.symm (hc a)) (hc i))
    simpa [htT] using congrArg t he
  exact ⟨R, α, β, γ, ε, δ, ζ, ht, hs, hz, hc a, fun i => base_point (hz i)⟩

#print axioms eliminate
#print axioms base_point
#print axioms cubic_from_products

end ProjectedCubic
