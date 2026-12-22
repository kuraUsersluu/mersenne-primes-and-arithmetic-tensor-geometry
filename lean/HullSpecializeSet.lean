import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Specialization on a finite set

Adjoin the entries of a finite set and their inverses. After passing to
a maximal quotient, all nonzero entries stay nonzero. Zariski's lemma
makes the quotient field finite-dimensional over the base field.
-/

namespace BinaryHull

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- A linear map to a finite extension that respects multiplication on a
prescribed finite set and does not kill any nonzero element of that set. -/
theorem specialize_set (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    (S : Set L) (hs : S.Finite) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : FiniteDimensional K F)
      (f : L →ₗ[K] F), (∀ a ∈ S, ∀ b ∈ S, f (a*b) = f a * f b) ∧
        (∀ a ∈ S, f a = 0 → a = 0) := by
  classical
  let T : Set L := S ∪ (fun x : L => x⁻¹) '' S
  have ht : T.Finite := hs.union (hs.image _)
  let R := Algebra.adjoin K T
  haveI : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite ht
  have hmem (a : L) (ha : a ∈ S) : a ∈ R := Algebra.subset_adjoin (Or.inl ha)
  have hinv (a : L) (ha : a ∈ S) : a⁻¹ ∈ R :=
    Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI := Ideal.Quotient.field m
  haveI : FiniteDimensional K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let π := Ideal.Quotient.mkₐ K m
  let j := R.val.toLinearMap
  have hj : Function.Injective j := fun _ _ h => Subtype.ext h
  let f := π.toLinearMap.comp j.leftInverse
  have hf (x : R) : f x.val = π x := by
    change π (j.leftInverse (j x)) = π x
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)]
  refine ⟨R ⧸ m, inferInstance, inferInstance, inferInstance, f, ?_, ?_⟩
  · intro a ha b hb
    let u : R := ⟨a, hmem a ha⟩
    let v : R := ⟨b, hmem b hb⟩
    change f (u*v).val = f u.val * f v.val
    rw [hf, hf, hf, map_mul]
  intro a ha hz
  by_contra hne
  let u : R := ⟨a, hmem a ha⟩
  let v : R := ⟨a⁻¹, hinv a ha⟩
  have he : u * v = 1 := Subtype.ext (mul_inv_cancel₀ hne)
  have hu : π u = 0 := (hf u).symm.trans hz
  have h := congrArg π he
  rw [map_mul, map_one, hu, zero_mul] at h
  exact zero_ne_one h

#print axioms specialize_set

end BinaryHull
