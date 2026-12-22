import CubicFinite
import CubicInfinite
import CubicScalar
import CubicIrreducible

/-!
# Projected products and plane cubics

For nonscalar T, infinite_simple gives simplicity over an infinite field.
Over a finite field, finite_projection below yields n ≤ q+3 or an
irreducible cubic, nonsingular over an algebraic closure, with at least
n distinct normalized base-field points. The conversion of a smooth
plane cubic into an elliptic curve and the point-count classification
are separate geometric inputs.

For scalar T, use scalar_generation and scalar_bound.
-/

namespace ProjectedCubic

open Polynomial

/-- The homogeneous equation, with all terms on the left. -/
def homogeneous {F : Type} [CommRing F] (γ ε δ ζ x y z : F) : F :=
  y ^ 2 * z - (γ * x + ε * z) * y * z - (x ^ 3 + δ * x ^ 2 * z + ζ * x * z ^ 2)

variable {K : Type} [Field K]

theorem affine_chart (γ ε δ ζ x y : K) :
    homogeneous γ ε δ ζ x y 1 = 0 ↔ Equation γ ε δ ζ x y := by
  simp [homogeneous, Equation, sub_eq_zero]

/-- Points with Z=0 have X=0. The only nonzero representatives
are the nonzero multiples of (0,1,0). -/
theorem at_infinity (γ ε δ ζ x y : K) :
    homogeneous γ ε δ ζ x y 0 = 0 ↔ x = 0 := by
  simp [homogeneous]

/-- The Z derivative in the Y=1 chart is one at the point at infinity. -/
theorem regular_infinity (γ ε δ ζ : K) :
    (derivative (homogeneous (C γ) (C ε) (C δ) (C ζ) 0 1 X)).eval 0 = 1 := by
  simp [homogeneous, derivative_mul]

/-- A normalized point has Z=1 or is the single representative (0,1,0). -/
def Normalized (γ ε δ ζ : K) (p : K × K × K) : Prop :=
  homogeneous γ ε δ ζ p.1 p.2.1 p.2.2 = 0 ∧
    (p.2.2 = 1 ∨ p = (0, 1, 0))

private theorem add_infinity {γ ε δ ζ : K} {J : Type} (p : J ↪ K × K)
    (hp : ∀ i, Equation γ ε δ ζ (p i).1 (p i).2) :
    ∃ q : Option J ↪ K × K × K, ∀ i, Normalized γ ε δ ζ (q i) := by
  let q (i : Option J) : K × K × K := i.elim (0, 1, 0) (fun j => ((p j).1, (p j).2, 1))
  have hq : Function.Injective q := by
    rintro (_|i) (_|j) he
    · rfl
    · exact (zero_ne_one (α := K) (congrArg (fun t => t.2.2) he)).elim
    · exact (one_ne_zero (α := K) (congrArg (fun t => t.2.2) he)).elim
    · apply congrArg some
      apply p.injective
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg (fun t => t.2.1) he
      exact Prod.ext h₁ h₂
  refine ⟨⟨q, hq⟩, ?_⟩
  rintro (_|i)
  · exact ⟨(at_infinity γ ε δ ζ 0 1).mpr rfl, Or.inr rfl⟩
  exact ⟨(affine_chart _ _ _ _ _ _).mpr (hp i), Or.inl rfl⟩

variable {L I : Type} [Field L] [Algebra K L] {T : L} {u : I → L} {A : I → I → K}

/-- The finite-field alternative, including both the extra affine point
and the point at infinity. The size n only needs to satisfy n ≤ |I|+2. -/
theorem finite_projection [Fintype K] [Fintype I] {n : ℕ}
    (hs : 3 ≤ Fintype.card I) (hn : n ≤ Fintype.card I + 2)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A) :
    n ≤ Fintype.card K + 3 ∨
    ∃ γ ε δ ζ : K,
      Irreducible (affinePolynomial (algebraMap K (AlgebraicClosure K) γ)
        (algebraMap K (AlgebraicClosure K) ε) (algebraMap K (AlgebraicClosure K) δ)
        (algebraMap K (AlgebraicClosure K) ζ)) ∧
      (∀ x y : AlgebraicClosure K, ¬ Singular (algebraMap K (AlgebraicClosure K) γ)
        (algebraMap K (AlgebraicClosure K) ε) (algebraMap K (AlgebraicClosure K) δ)
        (algebraMap K (AlgebraicClosure K) ζ) x y) ∧
      ∃ p : Fin n ↪ K × K × K, ∀ i, Normalized γ ε δ ζ (p i) := by
  rcases finite_alternatives (AlgebraicClosure K) hs hi hp with h | ⟨γ, ε, δ, ζ, he, p, hq⟩
  · exact Or.inl (by omega)
  obtain ⟨q, hr⟩ := add_infinity p hq
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Option (Option I)) by
      rw [Fintype.card_fin, Fintype.card_option, Fintype.card_option]
      exact hn)
  exact Or.inr ⟨γ, ε, δ, ζ, irreducible_affine _ _ _ _, he, e.trans q, fun i => hr (e i)⟩

#print axioms affine_chart
#print axioms at_infinity
#print axioms regular_infinity
#print axioms finite_projection

end ProjectedCubic
