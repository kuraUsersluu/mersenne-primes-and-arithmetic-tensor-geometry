import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A primitive linear combination from two separable directions

For each scalar c, partition the embeddings by equality on a + c b.
Over an infinite ground field two different scalars give the same partition.
If b is separable over one of the two simple fields, that field is the
whole extension. No separability over the ground field is assumed.
-/

namespace ProjectedCubic

open IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {a b : L}

private theorem other_generator (hg : adjoin K ({a, b} : Set L) = ⊤)
    (c : K) (M : IntermediateField K L) (hz : a + c • b ∈ M) :
    adjoin M ({b} : Set L) = ⊤ := by
  let F := (adjoin M ({b} : Set L)).restrictScalars K
  have hb : b ∈ F := mem_adjoin_simple_self M b
  have he : a + c • b ∈ F :=
    (adjoin M ({b} : Set L)).algebraMap_mem (⟨_, hz⟩ : M)
  have ha : a ∈ F := by
    rw [← add_sub_cancel_right a (c • b)]
    exact F.sub_mem he (F.smul_mem hb)
  have hall : adjoin K ({a, b} : Set L) ≤ F :=
    adjoin_le_iff.mpr (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  rw [hg] at hall
  exact top_unique (fun z _ => hall (show z ∈ (⊤ : IntermediateField K L) from mem_top))

private theorem hom_ext {F E Ω : Type} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω] {x : E}
    (hg : adjoin F ({x} : Set E) = ⊤) (f g : E →ₐ[F] Ω) (he : f x = g x) : f = g := by
  apply AlgHom.ext
  intro z
  have hz : z ∈ adjoin F ({x} : Set E) := by rw [hg]; exact mem_top
  refine adjoin_induction F (p := fun y _ => f y = g y) ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ rfl
    exact he
  · intro c
    rw [f.commutes, g.commutes]
  · intro v w _ _ hv hw
    rw [map_add, map_add, hv, hw]
  · intro v _ hv
    rw [map_inv₀, map_inv₀, hv]
  · intro v w _ _ hv hw
    rw [map_mul, map_mul, hv, hw]

variable [FiniteDimensional K L]

private theorem primitive_of_same_partition
    (hg : adjoin K ({a, b} : Set L) = ⊤)
    {c d : K} (hcd : c ≠ d)
    (h : ∀ f g : L →ₐ[K] AlgebraicClosure L,
      f (a + c • b) = g (a + c • b) → f (a + d • b) = g (a + d • b))
    (hs : IsSeparable (adjoin K ({a + c • b} : Set L)) b) :
    adjoin K ({a + c • b} : Set L) = ⊤ := by
  let M := adjoin K ({a + c • b} : Set L)
  have hz : a + c • b ∈ M := mem_adjoin_simple_self K _
  have hb := other_generator hg c M hz
  haveI : Algebra.IsSeparable M L := by
    apply (separableClosure.eq_top_iff M L).mp
    apply top_unique
    rw [← hb]
    exact adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hs)
  have hu (f g : L →ₐ[M] AlgebraicClosure L) : f = g := by
    have hc : f (a + c • b) = g (a + c • b) :=
      (f.commutes (⟨_, hz⟩ : M)).trans (g.commutes (⟨_, hz⟩ : M)).symm
    have hd : f (a + d • b) = g (a + d • b) :=
      h (f.restrictScalars K) (g.restrictScalars K) hc
    have he : f ((c - d) • b) = g ((c - d) • b) := by
      rw [show (c - d) • b = (a + c • b) - (a + d • b) by
        rw [sub_smul, add_sub_add_left_eq_sub]]
      rw [map_sub, map_sub, hc, hd]
    change (f.restrictScalars K) ((c - d) • b) = (g.restrictScalars K) ((c - d) • b) at he
    rw [map_smul, map_smul] at he
    exact hom_ext hb f g (smul_right_injective _ (sub_ne_zero.mpr hcd) he)
  have hcard := Fintype.card_le_of_injective
    (fun _ : L →ₐ[M] AlgebraicClosure L => ()) (fun f g _ => hu f g)
  rw [AlgHom.card M L (AlgebraicClosure L), Fintype.card_unit] at hcard
  exact finrank_eq_one_iff_eq_top.mp (le_antisymm hcard finrank_pos)

/-- At most one bad direction suffices for a primitive element. -/
theorem primitive_direction [Infinite K] (hg : adjoin K ({a, b} : Set L) = ⊤)
    (hs : ∀ c d : K, c ≠ d →
      IsSeparable (adjoin K ({a + c • b} : Set L)) b ∨
      IsSeparable (adjoin K ({a + d • b} : Set L)) b) :
    ∃ c : K, adjoin K ({a + c • b} : Set L) = ⊤ := by
  let f (c : K) (σ τ : L →ₐ[K] AlgebraicClosure L) :=
    σ (a + c • b) = τ (a + c • b)
  obtain ⟨c, d, hcd, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases hs c d hcd with h | h
  · exact ⟨c, primitive_of_same_partition hg hcd
      (fun σ τ => Eq.mp (congrFun (congrFun he σ) τ)) h⟩
  exact ⟨d, primitive_of_same_partition hg hcd.symm
    (fun σ τ => Eq.mpr (congrFun (congrFun he σ) τ)) h⟩

#print axioms primitive_direction

end ProjectedCubic
