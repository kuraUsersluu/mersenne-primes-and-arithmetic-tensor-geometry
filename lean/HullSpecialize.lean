import HullSpecializeSet
import ProductDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Specializing the square of a binary input space

Specialization on the finite union of the input space and its square
preserves the rank of the product space. A linear left inverse on that
square transports the original decoder to the finite extension.
-/

namespace BinaryHull

open Module Submodule

variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]

private theorem range_product_image {E : Type} [AddCommGroup E] [Module K E]
    (X Y : E →ₗ[K] L) (f : L →ₗ[K] F)
    (hf : ∀ u v, f (X u * Y v) = f (X u) * f (Y v)) :
    LinearMap.range (f.comp X) * LinearMap.range (f.comp Y) =
      (LinearMap.range X * LinearMap.range Y).map f := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨X u * Y v, mul_mem_mul ⟨u, rfl⟩ ⟨v, rfl⟩, hf u v⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  rw [Submodule.mem_comap, hf]
  exact mul_mem_mul ⟨u, rfl⟩ ⟨v, rfl⟩

/-- The same specialization can preserve the product rank for different
input maps. No finite-dimensional hypothesis is needed on the source field. -/
theorem specialize_product [Finite K] {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (X Y : E →ₗ[K] L) (D : L →ₗ[K] E) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : FiniteDimensional K F)
      (f : L →ₗ[K] F) (D' : F →ₗ[K] E),
      (∀ u v, D' (f (X u) * f (Y v)) = D (X u * Y v)) ∧
      finrank K ↥(LinearMap.range (f.comp X) * LinearMap.range (f.comp Y)) =
        finrank K ↥(LinearMap.range X * LinearMap.range Y) := by
  classical
  let A := LinearMap.range X
  let B := LinearMap.range Y
  let M := A * B
  let S : Set L := ((A : Set L) ∪ (B : Set L)) ∪ (M : Set L)
  haveI : FiniteDimensional K M := ProductSpaces.finite_product A B
  haveI : Finite A := Module.finite_of_finite K
  haveI : Finite B := Module.finite_of_finite K
  haveI : Finite M := Module.finite_of_finite K
  have hs : S.Finite := ((Set.toFinite (A : Set L)).union
    (Set.toFinite (B : Set L))).union (Set.toFinite (M : Set L))
  obtain ⟨F, hF, hKF, hdim, f, hmul, hzero⟩ := specialize_set K S hs
  have hf (u v : E) : f (X u * Y v) = f (X u) * f (Y v) :=
    hmul _ (Or.inl (Or.inl ⟨u, rfl⟩)) _ (Or.inl (Or.inr ⟨v, rfl⟩))
  let g := f.domRestrict M
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    exact Subtype.ext (hzero _ (Or.inr a.property) ha)
  let D' := (D.domRestrict M).comp g.leftInverse
  refine ⟨F, hF, hKF, hdim, f, D', ?_, ?_⟩
  · intro u v
    rw [← hf]
    let w : M := ⟨X u * Y v, mul_mem_mul ⟨u, rfl⟩ ⟨v, rfl⟩⟩
    change D (g.leftInverse (g w)).val = D w.val
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hg)]
  rw [range_product_image X Y f hf]
  have he := LinearMap.finrank_range_of_inj hg
  rw [LinearMap.range_domRestrict] at he
  exact he

/-- A binary diagonal over any extension specializes to one over a
finite extension with the same dimension of the square of the input. -/
theorem specialize_square {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
    (X : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
    (h : ∀ u v, D (X u * X v) = u * v) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod 2) F) (_ : FiniteDimensional (ZMod 2) F)
      (X' : (Fin n → ZMod 2) →ₗ[ZMod 2] F) (D' : F →ₗ[ZMod 2] (Fin n → ZMod 2)),
      (∀ u v, D' (X' u * X' v) = u * v) ∧
      finrank (ZMod 2) ↥(LinearMap.range X' * LinearMap.range X') =
        finrank (ZMod 2) ↥(LinearMap.range X * LinearMap.range X) := by
  obtain ⟨F, hF, hKF, hdim, f, D', hf, hr⟩ := specialize_product X X D
  exact ⟨F, hF, hKF, hdim, f.comp X, D', fun u v => (hf u v).trans (h u v), hr⟩

#print axioms specialize_product
#print axioms specialize_square

end BinaryHull
