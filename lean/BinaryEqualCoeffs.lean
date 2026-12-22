import BinaryLists
import BinaryRemainder

/-!
# Removing a common remainder in two coincident lists

For i ≠ j the products yᵢ yⱼ have a common class modulo the span of y
on a suitable set of indices. To correct a representative of this class
in coordinate k, we compare products whose indices avoid k. The test
against xₖ yₖ is unchanged if either factor is replaced by any other
allowed entry. A square can therefore be used to compute the correction.
-/

namespace BinarySubrank.Lists

open Finset

variable {J L : Type} [DecidableEq J] [Fintype J] [Field L] [Algebra (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y : J → L} (h : Lists φ x y y)

include h

private theorem two_coordinates {z : L} (hz : z ∈ space (ZMod 2) y) {i j : J}
    (hij : i ≠ j) (h0 : ∀ k, k ≠ i → k ≠ j → φ (z * x k * y k) = 0) :
    ∃ a b : ZMod 2, z = a • y i + b • y j := by
  let c (k : J) := φ (z * x k * y k)
  refine ⟨c i,c j,?_⟩
  calc
    z = ∑ k, c k • y k := h.swap12.expand hz
    _ = ∑ k ∈ ({i,j} : Finset J), c k • y k := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [show c k = 0 from h0 k hk.1 hk.2, zero_smul]
    _ = _ := by rw [sum_insert (by simpa using hij), sum_singleton]

omit [Fintype J] in
private theorem change_entry {i a j k : J}
    (ha : y i * y k - y a * y k ∈ space (ZMod 2) y) (hkj : k ≠ j) :
    φ (y i * y j * x k * y k) = φ (y a * y j * x k * y k) := by
  have he := h.swap12.entry ha hkj
  rw [sub_mul, sub_mul, map_sub, sub_eq_zero] at he
  calc
    _ = φ (y i * y k * x k * y j) := congrArg φ (by ac_rfl)
    _ = φ (y a * y k * x k * y j) := he
    _ = _ := congrArg φ (by ac_rfl)

private theorem read_coefficient (c : J → ZMod 2) (k : J) :
    φ ((∑ i, c i • y i) * x k * y k) = c k := by
  rw [sum_mul, sum_mul, map_sum, sum_eq_single k]
  · rw [smul_mul_assoc, smul_mul_assoc, map_smul, h.swap12.diag]
    simp
  · intro i _ hik
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, h.swap12.diag]
    simp [hik]
  · simp

variable [CharP L 2]

/-- If all off-diagonal products through one index lie in the span of y,
their coefficients outside the two indices vanish. This is impossible
over the binary field as soon as there are three indices. -/
theorem no_isolated (hn : 3 ≤ Fintype.card J) (i : J) :
    ∃ j, i ≠ j ∧ y i * y j ∉ space (ZMod 2) y := by
  by_contra hn'
  have hm (j : J) (hij : i ≠ j) : y i * y j ∈ space (ZMod 2) y :=
    Classical.byContradiction fun h0 => hn' ⟨j,hij,h0⟩
  apply no_line hn h.swap12.independent i
  intro j hij
  apply h.two_coordinates (hm j hij) hij
  intro k hki hkj
  have he := h.swap12.entry (hm k hki.symm) hkj
  exact (congrArg φ (by ac_rfl : y i * y j * x k * y k = y i * y k * x k * y j)).trans he

/-- On a set S where the products have a common class modulo the span,
assume also that for any external k the products with k have a common
class as the other index varies in S. Four indices then suffice for
the binary obstruction. -/
theorem no_common_class (S : Finset J) (hs : 4 ≤ S.card) (T : L)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → y i * y j - T ∈ space (ZMod 2) y)
    (hr : ∀ i ∈ S, ∀ a ∈ S, ∀ k, k ≠ i → k ≠ a →
      y i * y k - y a * y k ∈ space (ZMod 2) y) : False := by
  have ha (k : J) : ∃ a ∈ S, k ≠ a := by
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
    by_cases hki : k = i
    · exact ⟨j,hj,hki.symm ▸ hij⟩
    · exact ⟨i,hi,hki⟩
  choose a ha hka using ha
  let c (k : J) := φ ((y (a k) * y (a k) - T) * x k * y k)
  let v := ∑ k, c k • y k
  have hv : v ∈ space (ZMod 2) y := (space (ZMod 2) y).sum_mem fun k _ =>
    (space (ZMod 2) y).smul_mem _ (in_space _ y k)
  let e : Option S → Option J := Option.map Subtype.val
  have hinj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e]
  have hi : LinearIndependent (ZMod 2) (fun i : Option S =>
      i.elim (1 : L) (fun j : S => y j)) := by
    have he : (fun i : Option S => i.elim (1 : L) (fun j : S => y j)) =
        (fun i : Option J => i.elim (1 : L) y) ∘ e := by
      funext i
      cases i <;> rfl
    rw [he]
    exact h.swap12.independent.comp e hinj
  apply no_remainder (by rwa [Fintype.card_coe] : 4 ≤ Fintype.card S) hi (v + T)
  intro i j hij
  have hne : (i : J) ≠ (j : J) := fun he => hij (Subtype.ext he)
  have hz := (space (ZMod 2) y).sub_mem (hp i i.property j j.property hne) hv
  have hzero (k : J) (hki : k ≠ i) (hkj : k ≠ j) :
      φ ((y i * y j - T - v) * x k * y k) = 0 := by
    have he : φ (y i * y j * x k * y k) = φ (y (a k) * y (a k) * x k * y k) := by
      rw [h.change_entry (hr i i.property _ (ha k) k hki (hka k)) hkj,
        mul_comm (y (a k)) (y j),
        h.change_entry (hr j j.property _ (ha k) k hkj (hka k)) (hka k)]
    rw [sub_mul, sub_mul, map_sub, sub_eq_zero, show φ (v * x k * y k) = c k from
      h.read_coefficient c k]
    unfold c
    rw [sub_mul, sub_mul, map_sub, sub_mul, sub_mul, map_sub, he]
  obtain ⟨r,s,hrs⟩ := h.two_coordinates hz hne hzero
  refine ⟨r,s,?_⟩
  rw [← add_assoc, ← hrs, sub_add_cancel, sub_add_cancel]

#print axioms no_isolated
#print axioms no_common_class

end BinarySubrank.Lists
