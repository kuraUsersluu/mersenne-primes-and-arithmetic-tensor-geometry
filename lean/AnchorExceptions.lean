import AnchorRatios
import AnchorSplit
import HullMinimum

/-!
# A pair differing in three coordinates

If proportional lists are impossible, the three exceptional sets cover
all coordinates. Choose a set of size at least three. In its pair of
lists two distinct ratios occur. Scaling one input makes the ratio one
outside the set. The comparison on the intersection bounds its size
from above by three.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

noncomputable def exceptions (X Y : (Fin n → K) →ₗ[K] L) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ¬ Close X Y i

theorem mem_exceptions (X Y : (Fin n → K) →ₗ[K] L) (i : Fin n) :
    i ∈ exceptions X Y ↔ ¬ Close X Y i := by
  classical
  simp [exceptions]

namespace Triple

variable [FiniteDimensional K L] {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}
    (h : Triple X Y Z f) (hn : 7 ≤ n) (hd : finrank K L = 2*n+1)
include h hn hd

theorem distinct : X ≠ Y := by
  intro he
  apply BinaryHull.impossible X (output f Z) _ hn hd
  exact fun u v => by rw [show X v = Y v by rw [he], h.decode]

theorem spans_distinct : LinearMap.range X ≠ LinearMap.range Y :=
  fun he => h.distinct hn hd (h.equal_of_range he)

theorem not_constant (a : L) (ha : a ≠ 0) : ¬ ∀ i, ratio X Y i = a := by
  intro he
  obtain ⟨_,hh⟩ := h.right_scale ha
  apply hh.distinct hn hd
  apply equal_of_columns
  intro i
  rw [column_scale]
  exact (div_eq_iff (h.swap.nonzero i)).mp (he i)

theorem has_close : ∃ i, Close X Y i := by
  let j : Fin n := ⟨0,by omega⟩
  by_contra! he
  exact h.not_constant hn hd _ (h.ratio_ne j) (fun i => h.other_ratio hn hd (he i) (he j))

theorem covered (i : Fin n) :
    i ∈ exceptions X Y ∨ i ∈ exceptions Y Z ∨ i ∈ exceptions Z X := by
  rw [mem_exceptions,mem_exceptions,mem_exceptions]
  by_contra! hs
  apply h.not_constant hn hd _ (h.ratio_ne i)
  intro j
  by_cases hj : Close X Y j
  · exact h.same_ratio hn hj hs.1
  obtain ⟨hy,hz⟩ := h.other_close hn hd hj
  have he := h.ratio_cycle j
  rw [h.cycle.same_ratio hn hy hs.2.1,h.cycle.cycle.same_ratio hn hz hs.2.2] at he
  exact mul_right_cancel₀ (mul_ne_zero (h.cycle.ratio_ne i) (h.cycle.cycle.ratio_ne i))
    (he.trans (h.ratio_cycle i).symm)

theorem three_somewhere :
    3 ≤ (exceptions X Y).card ∨ 3 ≤ (exceptions Y Z).card ∨ 3 ≤ (exceptions Z X).card := by
  have hu : Finset.univ ⊆ exceptions X Y ∪ (exceptions Y Z ∪ exceptions Z X) := by
    intro i _
    rw [Finset.mem_union,Finset.mem_union]
    exact h.covered hn hd i
  have he := Finset.card_le_card hu
  rw [Finset.card_univ,Fintype.card_fin] at he
  have h₁ := Finset.card_union_le (exceptions X Y) (exceptions Y Z ∪ exceptions Z X)
  have h₂ := Finset.card_union_le (exceptions Y Z) (exceptions Z X)
  omega

theorem two_ratios (hs : 3 ≤ (exceptions X Y).card) :
    ∃ (X' : (Fin n → K) →ₗ[K] L) (f' : L →ₗ[K] K) (s : Finset (Fin n)) (t : L),
      Triple X' Y Z f' ∧ s.card = 3 ∧ t ≠ 0 ∧ t ≠ 1 ∧
      (∀ i ∈ s, t * column X' i = column Y i) ∧ (∀ i ∉ s, column X' i = column Y i) ∧
      width X' Y ≤ n+1 ∧ n+1 < width (scale t X') Y := by
  obtain ⟨i,hi⟩ := h.has_close hn hd
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (exceptions X Y).card by omega)
  rw [mem_exceptions] at hj
  let a := ratio X Y i
  let b := ratio X Y j
  have ha : a ≠ 0 := h.ratio_ne i
  have hb : b ≠ 0 := h.ratio_ne j
  let t := a / b
  have ht : t ≠ 0 := div_ne_zero ha hb
  have ht1 : t ≠ 1 := by
    intro he
    have he' : ratio X Y i = ratio X Y j := (div_eq_one_iff_eq hb).mp he
    apply hj
    unfold Close at hi ⊢
    rw [← he']
    exact hi
  let X' := scale a⁻¹ X
  obtain ⟨f',hh⟩ := h.left_scale (inv_ne_zero ha)
  have hw (c : L) (hc : c ≠ 0) :
      width (scale c⁻¹ X) Y = width X (scale c Y) := by
    have he := width_scale X Y (b := 1) (inv_ne_zero hc)
    have hy : scale 1 Y = Y := by
      apply LinearMap.ext
      intro u
      rw [scale_apply,one_mul]
    rwa [hy,one_div,inv_inv] at he
  have hw₁ : width X' Y ≤ n+1 := by rw [show X' = scale a⁻¹ X from rfl,hw a ha]; exact hi
  have he : scale t X' = scale b⁻¹ X := by
    apply LinearMap.ext
    intro u
    change a / b * (a⁻¹ * X u) = b⁻¹ * X u
    rw [← mul_assoc, div_eq_mul_inv,mul_right_comm a b⁻¹ a⁻¹,mul_inv_cancel₀ ha,one_mul]
  have hw₂ : n+1 < width (scale t X') Y := by
    rw [he,hw b hb]
    exact lt_of_not_ge hj
  have hin : ∀ k ∈ exceptions X Y, t * column X' k = column Y k := by
    intro k hk
    have hk' := h.other_ratio hn hd ((mem_exceptions X Y k).mp hk) hj
    rw [← column_scale,he,column_scale]
    have he' : column X k = b * column Y k := (div_eq_iff (h.swap.nonzero k)).mp hk'
    rw [he',inv_mul_cancel_left₀ hb]
  refine ⟨X',f',exceptions X Y,t,hh,le_antisymm (hh.exception_count ht ht1 hin hw₁) hs,
    ht,ht1,hin,?_,hw₁,hw₂⟩
  intro k hk
  rw [mem_exceptions,not_not] at hk
  have hk' := h.same_ratio hn hk hi
  have he' : column X k = a * column Y k := (div_eq_iff (h.swap.nonzero k)).mp hk'
  change a⁻¹ * column X k = column Y k
  rw [he', inv_mul_cancel_left₀ ha]

#print axioms distinct
#print axioms spans_distinct
#print axioms not_constant
#print axioms has_close
#print axioms covered
#print axioms three_somewhere
#print axioms two_ratios

end Triple

#print axioms mem_exceptions

end BinaryAnchor
