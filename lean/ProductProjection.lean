import ProductDimension

/-!
# The two fields of ratios

After division by one nonzero member of each space we may assume that
both contain 1. If an intermediate field contains the first space but
misses an element of the second, a linear functional over that field
splits the second space into two nonzero parts. Both contribute to the
dimension of the product.
-/

namespace ProductSpaces

open Module Submodule

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem dimension_map_kernel {E D : Type} [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]
    (f : E →ₗ[K] D) (S : Submodule K E) [FiniteDimensional K S] :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rwa [(equivMapOfInjective S.subtype S.subtype_injective
    ((LinearMap.ker f).comap S.subtype)).finrank_eq, map_comap_subtype] at h

theorem product_bound_of_infinite
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥)
    (hi : ¬FiniteDimensional K E)
    (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) :
    finrank K A + finrank K B ≤ finrank K (A * B) + 1 := by
  refine product_lower (fun F h => Or.inl (hp F h)) A B ha hb fun h => hi ?_
  have ht := finite_product A B
  rw [h] at ht
  exact Module.Finite.of_surjective (⊤ : Submodule K E).subtype fun x => ⟨⟨x,trivial⟩,rfl⟩

theorem split_bound
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥)
    (hi : ¬FiniteDimensional K E)
    (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B]
    (ha : A ≠ ⊥)
    (f : E →ₗ[K] E) (hm : ∀ a ∈ A, ∀ z, f (a*z) = a * f z)
    (hr : B.map f ≠ ⊥) (hk : B ⊓ LinearMap.ker f ≠ ⊥) :
    2 * finrank K A + finrank K B ≤ finrank K (A * B) + 2 := by
  haveI := finite_product A B
  have hl : A * B.map f ≤ (A * B).map f := by
    apply Submodule.mul_le.mpr
    rintro a h _ ⟨b,hb,rfl⟩
    exact ⟨a*b, mul_mem_mul h hb, hm a h b⟩
  have ht : A * (B ⊓ LinearMap.ker f) ≤ (A * B) ⊓ LinearMap.ker f := by
    apply Submodule.mul_le.mpr
    intro a h b hb
    refine ⟨mul_mem_mul h hb.1, ?_⟩
    change f (a*b) = 0
    rw [hm a h,show f b = 0 from hb.2, mul_zero]
  have h₁ := product_bound_of_infinite hp hi A (B.map f) ha hr
  have h₂ := product_bound_of_infinite hp hi A (B ⊓ LinearMap.ker f) ha hk
  have h₃ := finrank_mono hl
  have h₄ := finrank_mono ht
  have h₅ := dimension_map_kernel f B
  have h₆ := dimension_map_kernel f (A * B)
  omega

theorem ratios_in_field
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥)
    (hi : ¬FiniteDimensional K E)
    (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B]
    (ha : A ≠ ⊥) (hb : (1 : E) ∈ B)
    (hd : finrank K (A * B) + 2 < 2 * finrank K A + finrank K B)
    (F : IntermediateField K E) (hF : ∀ a ∈ A, a ∈ F) :
    ∀ b ∈ B, b ∈ F := by
  intro b h
  by_contra hn
  have hb' : b ∉ span F {(1:E)} := by
    intro he
    obtain ⟨r,hr⟩ := mem_span_singleton.mp he
    rw [Algebra.smul_def, mul_one] at hr
    rw [← hr] at hn
    exact hn r.property
  obtain ⟨g,hg,hg₁⟩ := exists_le_ker_of_notMem hb'
  let f : E →ₗ[K] E := F.val.toLinearMap.comp (g.restrictScalars K)
  have hm (a : E) (h₁ : a ∈ A) (z : E) : f (a*z) = a * f z := by
    let r : F := ⟨a,hF a h₁⟩
    change (g (r • z) : E) = (r : E) * (g z : E)
    rw [map_smul]
    rfl
  have hr : B.map f ≠ ⊥ := by
    intro he
    have hh : f b ∈ B.map f := ⟨b,h,rfl⟩
    rw [he] at hh
    exact hg (Subtype.ext (show (g b : E) = 0 from hh))
  have hk : B ⊓ LinearMap.ker f ≠ ⊥ := by
    intro he
    have h₁ : g 1 = 0 := hg₁ (subset_span (Set.mem_singleton _))
    have hh : (1:E) ∈ B ⊓ LinearMap.ker f := ⟨hb, by
      change (g 1 : E) = 0
      rw [h₁]
      rfl⟩
    rw [he] at hh
    exact one_ne_zero hh
  exact hd.not_ge (split_bound hp hi A B ha f hm hr hk)

#print axioms dimension_map_kernel
#print axioms product_bound_of_infinite
#print axioms split_bound
#print axioms ratios_in_field

end ProductSpaces
