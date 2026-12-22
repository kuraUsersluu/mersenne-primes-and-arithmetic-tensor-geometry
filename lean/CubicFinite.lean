import CubicSingular
import CubicPoints
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Descent of a singular point over a finite field

Uniqueness fixes both coordinates under Frobenius. Consequently any
singular point over an extension gives the finite slope bound over the
base field. In the remaining case the columns and the extra point give
an injection into the affine solutions.
-/

namespace ProjectedCubic

open Polynomial

variable {K L E I : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  {γ ε δ ζ : K} {x y : E} {T : L} {u : I → L} {A : I → I → K}

private theorem singular_map {F G : Type} [Field F] [Field G] (f : F →+* G)
    {a b c d X Y : F} (hs : Singular a b c d X Y) :
    Singular (f a) (f b) (f c) (f d) (f X) (f Y) := by
  obtain ⟨hp, hy, hx⟩ := hs
  unfold Equation at hp
  exact ⟨by unfold Equation; simpa using congrArg f hp,
    by simpa [map_ofNat] using congrArg f hy, by simpa [map_ofNat] using congrArg f hx⟩

variable [Fintype K]

private theorem fixed_in_base (z : E) (hz : FiniteField.frobeniusAlgHom K E z = z) :
    ∃ t : K, algebraMap K E t = z := by
  have hs : Splits (X ^ Nat.card K - X : K[X]) := Polynomial.splits_X_pow_nat_card_sub_X
  have he : z ^ Nat.card K = z := by
    rw [Nat.card_eq_fintype_card]
    exact hz
  have hp : ((X ^ Nat.card K - X : K[X]).map (algebraMap K E)).IsRoot z := by
    simp only [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X,
      eval_sub, eval_pow, eval_X, he, sub_self]
  exact hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero K Finite.one_lt_card) hp

theorem singular_descent (hs : Singular (algebraMap K E γ) (algebraMap K E ε)
    (algebraMap K E δ) (algebraMap K E ζ) x y) :
    ∃ a b : K, algebraMap K E a = x ∧ algebraMap K E b = y ∧ Singular γ ε δ ζ a b := by
  let f := FiniteField.frobeniusAlgHom K E
  have hs' : Singular (algebraMap K E γ) (algebraMap K E ε)
      (algebraMap K E δ) (algebraMap K E ζ) (f x) (f y) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] using
      singular_map f.toRingHom hs
  obtain ⟨hx, hy⟩ := singular_unique hs hs'
  obtain ⟨a, rfl⟩ := fixed_in_base x hx
  obtain ⟨b, rfl⟩ := fixed_in_base y hy
  refine ⟨a, b, rfl, rfl, ?_⟩
  obtain ⟨hp, h₁, h₂⟩ := hs
  unfold Equation at hp
  refine ⟨?_, ?_, ?_⟩
  · unfold Equation
    apply (algebraMap K E).injective
    simpa using hp
  · apply (algebraMap K E).injective
    simpa [map_ofNat] using h₁
  · apply (algebraMap K E).injective
    simpa [map_ofNat] using h₂

/-- For any extension E, either there are at most q+1 selected columns
or the cubic has no singular point over E and has at least one more
affine base-field point than the number of selected columns. -/
theorem finite_alternatives (E : Type) [Field E] [Algebra K E] [Fintype I]
    (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A) :
    Fintype.card I ≤ Fintype.card K + 1 ∨
    ∃ γ ε δ ζ : K, (∀ x y : E, ¬ Singular (algebraMap K E γ) (algebraMap K E ε)
      (algebraMap K E δ) (algebraMap K E ζ) x y) ∧
      ∃ p : Option I ↪ K × K, ∀ i, Equation γ ε δ ζ (p i).1 (p i).2 := by
  obtain ⟨R, γ, ε, δ, ζ, p, _, _, hq, he⟩ := projected_cubic hn hi hp
  by_cases h : ∃ x y : E, Singular (algebraMap K E γ) (algebraMap K E ε)
      (algebraMap K E δ) (algebraMap K E ζ) x y
  · obtain ⟨x, y, hs⟩ := h
    obtain ⟨a, b, _, _, hb⟩ := singular_descent hs
    exact Or.inl (singular_bound p hq hb)
  have hs (x y : E) := fun hx => h ⟨x, y, hx⟩
  have ho : ε ≠ 0 ∨ ζ ≠ 0 := by
    by_contra! hz
    exact hs 0 0 (by simp [Singular, Equation, hz.1, hz.2])
  obtain ⟨y, hy, hm⟩ := he ho
  let g (i : Option I) := i.elim (0, y) (fun j => p j)
  have hg : Function.Injective g := by
    rintro (_|i) (_|j) h'
    · rfl
    · exact (hm j (Eq.symm h')).elim
    · exact (hm i h').elim
    · exact congrArg some (p.injective h')
  refine Or.inr ⟨γ, ε, δ, ζ, hs, ⟨g, hg⟩, ?_⟩
  rintro (_|i)
  · exact hy
  exact hq i

#print axioms singular_descent
#print axioms finite_alternatives

end ProjectedCubic
