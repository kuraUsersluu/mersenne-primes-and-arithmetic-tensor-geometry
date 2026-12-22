import AnchorData
import HullFixed

/-!
# Comparing two lists in the same field

If the two spans together have dimension at most n+1, their common
vectors have identical coordinates on a subspace of dimension at least
n−3. Thus two rescalings with this property coincide for n ≥ 7.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}

noncomputable def width (X Y : (Fin n → K) →ₗ[K] L) :=
  finrank K ↥(LinearMap.range X ⊔ LinearMap.range Y)

def overlap (X Y : (Fin n → K) →ₗ[K] L) :=
  (LinearMap.range Y).comap X

noncomputable def transfer (X Y : (Fin n → K) →ₗ[K] L) :=
  Y.leftInverse.comp X

namespace Triple

variable (h : Triple X Y Z f)
include h

theorem overlap_rank [FiniteDimensional K L] :
    width X Y + finrank K (overlap X Y) = n+n := by
  have he : (overlap X Y).map X = LinearMap.range X ⊓ LinearMap.range Y := by
    apply le_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨⟨u,rfl⟩,hu⟩
    rintro _ ⟨⟨v,rfl⟩,hv⟩
    exact ⟨v,hv,rfl⟩
  have hr := finrank_sup_add_finrank_inf_eq (LinearMap.range X) (LinearMap.range Y)
  rw [← he, ← (equivMapOfInjective X h.injective _).finrank_eq, h.rank, h.swap.rank] at hr
  exact hr

theorem transfer_value {v w} (hv : X v = Y w) : transfer X Y v = w := by
  change Y.leftInverse (X v) = w
  rw [hv]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h.swap.injective) w

theorem transfer_spec (v) (hv : v ∈ overlap X Y) : X v = Y (transfer X Y v) := by
  obtain ⟨w,hw⟩ := hv
  rw [h.transfer_value hw.symm,hw]

theorem transfer_cross : ∀ v ∈ overlap X Y, ∀ w ∈ overlap X Y,
    transfer X Y v * w = transfer X Y w * v := by
  intro v hv w hw
  have he : X w * Y (transfer X Y v) = X v * Y (transfer X Y w) := by
    rw [← h.transfer_spec _ hv,← h.transfer_spec _ hw,mul_comm]
  rw [mul_comm,← h.decode,he,h.decode,mul_comm]

theorem transfer_rank :
    finrank K ((overlap X Y).map (transfer X Y)) = finrank K (overlap X Y) := by
  let T := (transfer X Y).domRestrict (overlap X Y)
  have ht : Function.Injective T := by
    intro u v he
    apply Subtype.ext
    apply h.injective
    rw [h.transfer_spec _ u.property,h.transfer_spec _ v.property]
    exact congrArg Y he
  have he := LinearMap.finrank_range_of_inj ht
  unfold T at he
  rwa [LinearMap.range_domRestrict] at he

omit h in
theorem width_scale (X Y : (Fin n → K) →ₗ[K] L) {a b : L}
    (ha : a ≠ 0) :
    width (scale a X) (scale b Y) = width X (scale (b/a) Y) := by
  unfold width
  have he : (LinearMap.mulLeft K a).comp (LinearMap.mulLeft K (b / a)) =
      LinearMap.mulLeft K b := by
    apply LinearMap.ext
    intro w
    change a * (b / a * w) = b * w
    rw [← mul_assoc, mul_div_cancel₀ _ ha]
  rw [scale_range,scale_range,scale_range,← ProductSpaces.translate_dim
    (LinearMap.range X ⊔ _) ha,Submodule.map_sup, ← Submodule.map_comp,he]

theorem left_scale {a : L} (ha : a ≠ 0) :
    ∃ f', Triple (scale a X) Y Z f' := by
  have he := h.rescale ha one_ne_zero one_ne_zero
  have hs (V : (Fin n → K) →ₗ[K] L) : scale 1 V = V := by
    apply LinearMap.ext
    intro u
    rw [scale_apply,one_mul]
  rw [hs,hs] at he
  exact ⟨_,he⟩

theorem right_scale {a : L} (ha : a ≠ 0) :
    ∃ f', Triple X (scale a Y) Z f' := by
  obtain ⟨f',hh⟩ := h.swap.left_scale ha
  exact ⟨_,hh.swap⟩

variable [FiniteDimensional K L]

theorem agreement (hc : width X Y ≤ n+1) :
    n ≤ finrank K (LinearMap.ker (X - Y)) + 3 := by
  have hr := h.overlap_rank
  obtain ⟨T,hle,ht,ht'⟩ :=
    fixed_subspace (overlap X Y) (transfer X Y) (by omega)
      (by rw [h.transfer_rank]; omega) h.transfer_cross
  have ht'' : T ≤ LinearMap.ker (X - Y) := by
    intro v hv
    change X v - Y v = 0
    rw [h.transfer_spec _ (hle hv),ht' _ hv,sub_self]
  have := finrank_mono ht''
  omega

theorem unique_scale (hn : 7 ≤ n) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : width X (scale a Y) ≤ n+1) (h₂ : width X (scale b Y) ≤ n+1) : a = b := by
  obtain ⟨_,hf⟩ := h.right_scale ha
  obtain ⟨_,hg⟩ := h.right_scale hb
  have hr := hf.agreement h₁
  have hs := hg.agreement h₂
  let A := LinearMap.ker (X - scale a Y)
  let B := LinearMap.ker (X - scale b Y)
  have he : A ⊓ B ≠ ⊥ := by
    intro he
    have hi := finrank_sup_add_finrank_inf_eq A B
    have hu := finrank_le (A ⊔ B)
    rw [coordinate_rank] at hu
    rw [he, finrank_bot] at hi
    unfold A B at *
    omega
  obtain ⟨v,hv,hv0⟩ := exists_mem_ne_zero_of_ne_bot he
  have hne : Y v ≠ 0 := fun he => hv0 (h.swap.injective (he.trans (map_zero Y).symm))
  have hv₁ : X v - a * Y v = 0 := hv.1
  have hv₂ : X v - b * Y v = 0 := hv.2
  exact mul_right_cancel₀ hne ((sub_eq_zero.mp hv₁).symm.trans (sub_eq_zero.mp hv₂))

#print axioms overlap_rank
#print axioms transfer_value
#print axioms transfer_spec
#print axioms transfer_cross
#print axioms transfer_rank
#print axioms width_scale
#print axioms left_scale
#print axioms right_scale
#print axioms agreement
#print axioms unique_scale

end Triple

end BinaryAnchor
