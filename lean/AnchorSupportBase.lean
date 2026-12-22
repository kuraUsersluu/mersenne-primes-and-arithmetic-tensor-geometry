import AnchorLocalBasic

/-!
# The common intersection after normalization

The first space and the intersection of the other two are both in the
kernel of the functional and orthogonal to the sum of the other two.
Comparing the dimension of their sum with this bound controls the
codimension of the triple intersection.
-/

namespace BinaryAnchor.LocalData

open Module Submodule BinarySubrank

local notation "K" => ZMod 2
variable {m c : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K} (h : LocalData X Y Z f)

include h

theorem range_cut_general :
    LinearMap.range X ⊔ (LinearMap.range Y ⊓ LinearMap.range Z) ≤
      LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨h.x0 u, mem_orth.mpr ?_⟩
    intro a ha
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.mp ha
    rw [mul_add, map_add, h.xy, h.xz, zero_add]
  intro a ha
  obtain ⟨v, hv⟩ := ha.1
  obtain ⟨w, hw⟩ := ha.2
  refine ⟨by rw [← hv]; exact h.y0 v, mem_orth.mpr ?_⟩
  intro b hb
  obtain ⟨_, ⟨v', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := mem_sup.mp hb
  have hy : f (a * Y v') = 0 := by rw [← hw, mul_comm, h.yz]
  have hz : f (a * Z w') = 0 := by rw [← hv, h.yz]
  rw [mul_add, map_add, hy, hz, zero_add]

variable (hd : finrank K L = 2*m+1+c)
include hd

theorem cut_rank_general :
    finrank K ↥(LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z)) ≤
      finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) + c := by
  have hlt : LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) <
      orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
    refine lt_of_le_not_ge inf_le_right ?_
    intro he
    have ho : (1 : L) ∈ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
      apply mem_orth.mpr
      intro a ha
      obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.mp ha
      rw [one_mul, map_add, h.y0, h.z0, zero_add]
    exact one_ne_zero (h.one.symm.trans (show f 1 = 0 from (he ho).1))
  have hi := finrank_lt_finrank_of_lt hlt
  have hs := finrank_sup_add_finrank_inf_eq (LinearMap.range Y) (LinearMap.range Z)
  have ho := dim_orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z)
  rw [h.swap12.rank, h.cycle.cycle.rank] at hs
  omega

theorem common_rank :
    m ≤ finrank K ↥(LinearMap.range X ⊓ (LinearMap.range Y ⊓ LinearMap.range Z)) + c := by
  have hi := (finrank_mono h.range_cut_general).trans (h.cut_rank_general hd)
  have he := finrank_sup_add_finrank_inf_eq (LinearMap.range X)
    (LinearMap.range Y ⊓ LinearMap.range Z)
  rw [h.rank] at he
  omega

theorem pair_general :
    m ≤ finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) + c := by
  exact (h.common_rank hd).trans (Nat.add_le_add_right
    (finrank_mono (show LinearMap.range X ⊓ (LinearMap.range Y ⊓ LinearMap.range Z) ≤
      LinearMap.range Y ⊓ LinearMap.range Z from inf_le_right)) c)

#print axioms range_cut_general
#print axioms cut_rank_general
#print axioms common_rank
#print axioms pair_general

end BinaryAnchor.LocalData
