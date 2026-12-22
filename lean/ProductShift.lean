import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# A change of the two factors of a product space

If A is a proper nonzero space and B has dimension at least two,
some scalar x makes A and xB intersect without xB lying in A,
provided there is no proper intermediate field of finite degree. Otherwise A
would be stable under all ratios of nonzero elements of B.
-/

namespace ProductSpaces

open Module Submodule

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Multiplication by a nonzero scalar preserves the dimension of a subspace. -/
theorem translate_dim (B : Submodule K E) {b : E} (hb : b ≠ 0) :
    finrank K (B.map (LinearMap.mulLeft K b)) = finrank K B :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft K b)
    (show Function.Injective (LinearMap.mulLeft K b) from fun _ _ h => mul_left_cancel₀ hb h)
    B).finrank_eq.symm

theorem product_dim_left (A B : Submodule K E) [FiniteDimensional K (A * B)]
    (hb : B ≠ ⊥) :
    finrank K A ≤ finrank K (A * B) := by
  obtain ⟨b,hb,hb0⟩ := exists_mem_ne_zero_of_ne_bot hb
  rw [← translate_dim A hb0]
  apply finrank_mono
  rintro _ ⟨a,ha,rfl⟩
  exact mul_mem_mul_rev ha hb

private def multipliers (A : Submodule K E) : Subalgebra K E where
  carrier := {u | ∀ a ∈ A, u*a ∈ A}
  mul_mem' := by
    intro u v hu hv a ha
    rw [mul_assoc]
    exact hu _ (hv _ ha)
  add_mem' := by
    intro u v hu hv a ha
    rw [add_mul]
    exact A.add_mem (hu _ ha) (hv _ ha)
  algebraMap_mem' := by
    intro r a ha
    rw [← Algebra.smul_def]
    exact A.smul_mem r ha
  one_mem' := by
    intro a ha
    rwa [one_mul]
  zero_mem' := by
    intro a _
    rw [zero_mul]
    exact A.zero_mem

private def multiplierField (A : Submodule K E) [FiniteDimensional K A] :
    IntermediateField K E :=
  (multipliers A).toIntermediateField fun x hx => by
    intro a ha
    by_cases h : x = 0
    · rw [h, inv_zero, zero_mul]
      exact A.zero_mem
    have hl : A.map (LinearMap.mulLeft K x) ≤ A := by
      rintro _ ⟨u,hu,rfl⟩
      exact (show ∀ b ∈ A, x * b ∈ A from hx) _ hu
    have he := Submodule.eq_of_le_of_finrank_eq hl (translate_dim A h)
    obtain ⟨u,hu,rfl⟩ := show a ∈ A.map (LinearMap.mulLeft K x) by rwa [he]
    change x⁻¹ * (x * u) ∈ A
    rwa [inv_mul_cancel_left₀ h]

theorem scalar_of_preserves
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥ ∨ F = ⊤)
    (A : Submodule K E) [FiniteDimensional K A] (ha : A ≠ ⊥) (ht : A ≠ ⊤) {u : E}
    (hu : ∀ a ∈ A, u*a ∈ A) : ∃ c : K, algebraMap K E c = u := by
  let F := multiplierField A
  obtain ⟨a,hma,hna⟩ := exists_mem_ne_zero_of_ne_bot ha
  let ev : F →ₗ[K] A := ((LinearMap.mulRight K a).comp F.val.toLinearMap).codRestrict A
    (fun u => (show ∀ b ∈ A, u.val * b ∈ A from u.property) a hma)
  have hf : Function.Injective ev := by
    intro u v h
    apply Subtype.ext
    exact mul_right_cancel₀ hna (show u.val * a = v.val * a from
      congrArg (fun b : A => (b : E)) h)
  rcases hp F (Module.Finite.of_injective ev hf) with h|h
  · have hm : u ∈ F := hu
    rw [h] at hm
    exact IntermediateField.mem_bot.mp hm
  · exfalso
    apply ht
    apply top_unique
    intro v _
    have hm : v / a ∈ F := by rw [h]; trivial
    have hh : v / a * a ∈ A := (show ∀ b ∈ A, v / a * b ∈ A from hm) a hma
    rwa [div_mul_cancel₀ _ hna] at hh

theorem exists_shift
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥ ∨ F = ⊤)
    (A B : Submodule K E) [FiniteDimensional K A] (ha : A ≠ ⊥) (ht : A ≠ ⊤)
    (hb : B ≠ ⊥) (hd : 1 < finrank K B) :
    ∃ x : E, x ≠ 0 ∧ (∃ b ∈ B, b ≠ 0 ∧ x*b ∈ A) ∧
      ∃ c ∈ B, x*c ∉ A := by
  obtain ⟨b,hh,hb0⟩ := exists_mem_ne_zero_of_ne_bot hb
  by_contra hf
  have hrat (c : E) (hc : c ∈ B) (a : E) (h : a ∈ A) : c / b * a ∈ A := by
    by_cases ha0 : a = 0
    · rw [ha0,mul_zero]
      exact A.zero_mem
    rw [show c / b * a = a / b * c by rw [div_eq_mul_inv,div_eq_mul_inv]; ac_rfl]
    by_contra hn
    exact hf ⟨a/b,div_ne_zero ha0 hb0,⟨b,hh,hb0,by rwa [div_mul_cancel₀ _ hb0]⟩,c,hc,hn⟩
  have hl : B ≤ span K {b} := by
    intro c hc
    obtain ⟨r,hr⟩ := scalar_of_preserves hp A ha ht (hrat c hc)
    exact mem_span_singleton.mpr ⟨r,by rw [Algebra.smul_def,hr,div_mul_cancel₀ _ hb0]⟩
  have he := finrank_mono hl
  rw [finrank_span_singleton hb0] at he
  omega

#print axioms translate_dim
#print axioms product_dim_left
#print axioms scalar_of_preserves
#print axioms exists_shift

end ProductSpaces
