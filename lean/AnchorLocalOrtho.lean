import AnchorLocalBasic

/-!
# Orthogonality at a fixed index

In the ambient space the orthogonal complement of Y + Z contains 1
and the whole image of X. Intersecting this complement with ker f
removes at least one dimension. Equality in the resulting bound on
Y ∩ Z identifies that intersection of the complement with the image of X.
-/

namespace BinaryAnchor

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}

open BinarySubrank

variable [FiniteDimensional K L]

namespace LocalData

variable (h : LocalData X Y Z f)

include h

private theorem range_le :
    LinearMap.range X ≤ LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
  rintro _ ⟨u, rfl⟩
  refine ⟨h.x0 u, mem_orth.mpr ?_⟩
  intro a ha
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.mp ha
  rw [mul_add, map_add, h.xy, h.xz, zero_add]

private theorem strict_cut :
    LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) <
      orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
  refine lt_of_le_not_ge inf_le_right ?_
  intro he
  have ho : (1 : L) ∈ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
    apply mem_orth.mpr
    intro a ha
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.mp ha
    rw [one_mul, map_add, h.y0, h.z0, zero_add]
  exact one_ne_zero (h.one.symm.trans (show f 1 = 0 from (he ho).1))

variable (hm : 6 ≤ m) (hd : finrank K L = 2 * m + 3)

include hd

private theorem cut_rank :
    finrank K ↥(LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z)) ≤
      finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) + 2 := by
  have hi := finrank_lt_finrank_of_lt h.strict_cut
  have hs := finrank_sup_add_finrank_inf_eq (LinearMap.range Y) (LinearMap.range Z)
  have ho := dim_orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z)
  rw [h.swap12.rank, h.cycle.cycle.rank] at hs
  omega

theorem pair_lower : m - 2 ≤ finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) := by
  have hle := finrank_mono h.range_le
  rw [h.rank] at hle
  have hi := h.cut_rank hd
  omega

include hm

theorem mem_of_minimal (hyz : finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) = m - 2)
    {a : L} (ha : f a = 0) (hy : ∀ v, f (a * Y v) = 0) (hz : ∀ w, f (a * Z w) = 0) :
    a ∈ LinearMap.range X := by
  have hi := h.cut_rank hd
  rw [Submodule.eq_of_le_of_finrank_le h.range_le (by rw [h.rank]; omega)]
  refine ⟨ha, mem_orth.mpr ?_⟩
  intro b hb
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.mp hb
  rw [mul_add, map_add, hy, hz, zero_add]

theorem inf_le_of_minimal (hyz : finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) = m - 2) :
    LinearMap.range Y ⊓ LinearMap.range Z ≤ LinearMap.range X := by
  intro a ha
  obtain ⟨v, hv⟩ := ha.1
  obtain ⟨w, hw⟩ := ha.2
  refine h.mem_of_minimal hm hd hyz ?_ ?_ ?_
  · rw [← hv, h.y0]
  · intro b
    rw [← hw, mul_comm, h.yz]
  · intro c
    rw [← hv, h.yz]

#print axioms pair_lower
#print axioms mem_of_minimal
#print axioms inf_le_of_minimal

end LocalData

end BinaryAnchor
