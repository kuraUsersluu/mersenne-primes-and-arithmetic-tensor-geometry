import AnchorDeletion
import AnchorLocal

/-!
# Comparing normalized spans at each coordinate

At least two pairs have sum of dimension at most n+1. For a fixed pair
all coordinates with that property give the same ratio of columns.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

def ratio (X Y : (Fin n → K) →ₗ[K] L) (i : Fin n) := column X i / column Y i

def Close (X Y : (Fin n → K) →ₗ[K] L) (i : Fin n) : Prop :=
  width X (scale (ratio X Y i) Y) ≤ n+1

namespace Triple

variable {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K} (h : Triple X Y Z f)
include h

theorem ratio_ne (i : Fin n) : ratio X Y i ≠ 0 :=
  div_ne_zero (h.nonzero i) (h.swap.nonzero i)

theorem ratio_cycle (i : Fin n) : ratio X Y i * (ratio Y Z i * ratio Z X i) = 1 := by
  unfold ratio
  rw [div_mul_div_cancel₀ (h.cycle.cycle.nonzero i),
    div_mul_div_cancel₀ (h.swap.nonzero i), div_self (h.nonzero i)]

theorem close_iff (i : Fin n) :
    Close X Y i ↔
    width (scale (column X i)⁻¹ X) (scale (column Y i)⁻¹ Y) ≤ n+1 := by
  rw [width_scale X Y (inv_ne_zero (h.nonzero i)), inv_div_inv]
  rfl

variable [FiniteDimensional K L] (hn : 7 ≤ n) (hd : finrank K L = 2*n+1)

theorem same_ratio (hn : 7 ≤ n) {i j : Fin n} (hi : Close X Y i) (hj : Close X Y j) :
    ratio X Y i = ratio X Y j :=
  h.unique_scale hn (h.ratio_ne _) (h.ratio_ne _) hi hj

include hn hd

theorem one_close (i : Fin n) : Close X Y i ∨ Close Y Z i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hm : 6 ≤ m := by omega
    have hd' : finrank K L = 2*m+3 := by omega
    have h' := h.rescale (inv_ne_zero (h.nonzero i))
      (inv_ne_zero (h.swap.nonzero i)) (inv_ne_zero (h.cycle.cycle.nonzero i))
    have hx : column (scale (column X i)⁻¹ X) i = 1 := inv_mul_cancel₀ (h.nonzero i)
    have hy : column (scale (column Y i)⁻¹ Y) i = 1 := inv_mul_cancel₀ (h.swap.nonzero i)
    have hz : column (scale (column Z i)⁻¹ Z) i = 1 := inv_mul_cancel₀ (h.cycle.cycle.nonzero i)
    have ht := h'.after_removal i hx hy hz
    have hb := h'.width_deleted i hx hy hz
    have hc := h'.cycle.width_deleted i hy hz hx
    have hl := ht.pair_lower hd'
    have hl' := ht.cycle.cycle.pair_lower hd'
    rw [h.close_iff,h.cycle.close_iff]
    by_contra! he
    exact ht.two_minimal hm hd' (by omega) (by omega)

theorem other_close {i : Fin n} (hi : ¬Close X Y i) : Close Y Z i ∧ Close Z X i :=
  ⟨(h.one_close hn hd i).resolve_left hi,(h.cycle.cycle.one_close hn hd i).resolve_right hi⟩

theorem other_ratio {i j : Fin n} (hi : ¬Close X Y i) (hj : ¬Close X Y j) :
    ratio X Y i = ratio X Y j := by
  obtain ⟨hi',hi''⟩ := h.other_close hn hd hi
  obtain ⟨hj',hj''⟩ := h.other_close hn hd hj
  have he := h.ratio_cycle i
  rw [h.cycle.same_ratio hn hi' hj',h.cycle.cycle.same_ratio hn hi'' hj''] at he
  exact mul_right_cancel₀ (mul_ne_zero (h.cycle.ratio_ne j) (h.cycle.cycle.ratio_ne j))
    (he.trans (h.ratio_cycle j).symm)

#print axioms ratio_ne
#print axioms ratio_cycle
#print axioms close_iff
#print axioms same_ratio
#print axioms one_close
#print axioms other_close
#print axioms other_ratio

end Triple

end BinaryAnchor
