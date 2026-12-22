import AnchorRatios
import AnchorSplit

/-!
# Column ratios at different indices

The sum of the normalized spans has dimension n plus the codimension of
their intersection in either span. Distinct ratios force the sum of
these two codimensions to be at least n/3.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull
local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

noncomputable def excess (X Y : (Fin n → K) →ₗ[K] L) (i : Fin n) : ℕ :=
  width X (scale (ratio X Y i) Y) - n

namespace Triple

variable [FiniteDimensional K L] {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}
    (h : Triple X Y Z f)

include h

theorem agreement_general {d : ℕ} (hc : width X Y ≤ n+d) :
    n ≤ finrank K (LinearMap.ker (X-Y)) + 3*d := by
  have hr := h.overlap_rank
  obtain ⟨T,hle,ht,ht'⟩ :=
    fixed_codimension d (overlap X Y) (transfer X Y) (by omega)
      (by rw [h.transfer_rank]; omega) h.transfer_cross
  have ht'' : T ≤ LinearMap.ker (X-Y) := by
    intro v hv
    change X v - Y v = 0
    rw [h.transfer_spec _ (hle hv),ht' _ hv,sub_self]
  have := finrank_mono ht''
  omega

theorem sum_excess {i j : Fin n} (hd : ratio X Y i ≠ ratio X Y j) :
    n ≤ 3*excess X Y i + 3*excess X Y j := by
  let a := ratio X Y i
  let b := ratio X Y j
  obtain ⟨_,hf⟩ := h.right_scale (h.ratio_ne i)
  obtain ⟨_,hg⟩ := h.right_scale (h.ratio_ne j)
  let A := LinearMap.ker (X - scale a Y)
  let B := LinearMap.ker (X - scale b Y)
  have ha : n ≤ finrank K A + 3*excess X Y i :=
    hf.agreement_general (by unfold excess; omega)
  have hb : n ≤ finrank K B + 3*excess X Y j :=
    hg.agreement_general (by unfold excess; omega)
  have he : A ⊓ B = ⊥ := by
    apply bot_unique
    intro v hv
    change v = 0
    have hv₁ : X v - a * Y v = 0 := hv.1
    have hv₂ : X v - b * Y v = 0 := hv.2
    by_contra hv0
    have hn : Y v ≠ 0 := fun h₀ => hv0 (h.swap.injective (h₀.trans (map_zero Y).symm))
    exact hd (mul_right_cancel₀ hn ((sub_eq_zero.mp hv₁).symm.trans (sub_eq_zero.mp hv₂)))
  have hi := finrank_sup_add_finrank_inf_eq A B
  have hu := finrank_le (A ⊔ B)
  rw [coordinate_rank] at hu
  rw [he,finrank_bot] at hi
  omega

omit [FiniteDimensional K L] in
theorem two_changes {i j : Fin n} (he : ratio X Y i ≠ ratio X Y j) :
    ratio Y Z i ≠ ratio Y Z j ∨ ratio Z X i ≠ ratio Z X j := by
  by_contra! hh
  have h₁ := h.ratio_cycle i
  rw [hh.1,hh.2] at h₁
  exact he (mul_right_cancel₀ (mul_ne_zero (h.cycle.ratio_ne j) (h.cycle.cycle.ratio_ne j))
    (h₁.trans (h.ratio_cycle j).symm))

omit [FiniteDimensional K L] in
theorem normalized_width (i : Fin n) :
    width (scale (column X i)⁻¹ X) (scale (column Y i)⁻¹ Y) =
    width X (scale (ratio X Y i) Y) := by
  rw [width_scale X Y (inv_ne_zero (h.nonzero i)),inv_div_inv]
  rfl

omit h in
theorem deletion_excess {m : ℕ}
    {P Q R : (Fin (m+1) → K) →ₗ[K] L} {g : L →ₗ[K] K}
    (H : Triple P Q R g) (i : Fin (m+1)) :
    excess P Q i ≤ m - finrank K ↥(
      LinearMap.range (removeColumn (scale (column P i)⁻¹ P) i) ⊓
      LinearMap.range (removeColumn (scale (column Q i)⁻¹ Q) i)) := by
  have h' := H.rescale (inv_ne_zero (H.nonzero i))
    (inv_ne_zero (H.swap.nonzero i)) (inv_ne_zero (H.cycle.cycle.nonzero i))
  have hd := h'.width_deleted i (inv_mul_cancel₀ (H.nonzero i))
    (inv_mul_cancel₀ (H.swap.nonzero i)) (inv_mul_cancel₀ (H.cycle.cycle.nonzero i))
  rw [H.normalized_width] at hd
  unfold excess
  omega

#print axioms agreement_general
#print axioms sum_excess
#print axioms two_changes
#print axioms normalized_width
#print axioms deletion_excess

end Triple

end BinaryAnchor
