import BinaryMissing

/-!
# Coordinates on the common intersection

Every coordinate is nonzero somewhere on the intersection. On that
intersection the two coordinate functionals at the same index are
proportional by commutativity. The only nonzero binary scalar is 1.
-/

namespace BinarySubrank.Lists

open Module

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L]
  [Algebra (ZMod 2) L] [CharP L 2] [FiniteDimensional (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y z : J → L} (h : Lists φ x y z)
  (hn : 5 ≤ Fintype.card J) (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
  (hxy : space (ZMod 2) x ≠ space (ZMod 2) y)
  (hxz : space (ZMod 2) x ≠ space (ZMod 2) z)
  (hyz : space (ZMod 2) y ≠ space (ZMod 2) z)

include h hn hd hxy hxz hyz

theorem coordinate_one (s : J) :
    ∃ u ∈ space (ZMod 2) x, u ∈ space (ZMod 2) y ∧ φ (u * y s * z s) = 1 := by
  by_cases hs : x s ∈ space (ZMod 2) y
  · exact ⟨x s,in_space _ _ _,hs,by simp [h.diag]⟩
  have hi : ∃ i, i ≠ s ∧ x i ∉ space (ZMod 2) y := by
    by_contra he
    have hh (i) (his : i ≠ s) : x i ∈ space (ZMod 2) y :=
      Classical.byContradiction fun hg => he ⟨i,his,hg⟩
    exact h.missing_impossible hn hd s (h.outside_square hd hxz (in_space _ x s) hs)
      hh (fun i his => h.in_third hd hxy (in_space _ x i) (hh i his)) hyz
  obtain ⟨i,his,hi⟩ := hi
  refine ⟨x s - x i, (space _ x).sub_mem (in_space _ x s) (in_space _ x i),
    h.outside_sub hd (in_space _ x s) hs (in_space _ x i) hi, ?_⟩
  simp [sub_mul,map_sub,h.diag,his]

theorem matching_coordinates {w : L} (hw : w ∈ space (ZMod 2) x)
    (hw' : w ∈ space (ZMod 2) y) (s : J) :
    φ (w * y s * z s) = φ (w * x s * z s) := by
  obtain ⟨u,hux,huy,hu⟩ := h.coordinate_one hn hd hxy hxz hyz s
  obtain ⟨v,hvy,hvx,hv⟩ := h.swap12.coordinate_one hn hd hxy.symm hyz hxz s
  have symm {a b : L} (ha : a ∈ space (ZMod 2) x) (ha' : a ∈ space (ZMod 2) y)
      (hb : b ∈ space (ZMod 2) x) (hb' : b ∈ space (ZMod 2) y) :
      φ (a * y s * z s) * φ (b * x s * z s) =
        φ (b * y s * z s) * φ (a * x s * z s) := by
    rw [mul_comm b (x s),← h.shared ha hb',mul_comm a b,h.shared hb ha',mul_comm (x s) a]
  have he := symm hux huy hvx hvy
  rw [hu,hv,one_mul] at he
  have hb : φ (u * x s * z s) = 1 := by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (φ (u * x s * z s)) with h0|h1
    · rw [h0,mul_zero] at he
      exact (one_ne_zero he).elim
    · exact h1
  have ht := symm hw hw' hux huy
  rwa [hb,hu,mul_one,one_mul] at ht

theorem same_expansion {w : L} (hw : w ∈ space (ZMod 2) x)
    (hw' : w ∈ space (ZMod 2) y) :
    w = ∑ k, φ (w * y k * z k) • y k := by
  conv_lhs => rw [h.swap12.expand hw']
  exact Finset.sum_congr rfl fun i _ => by rw [h.matching_coordinates hn hd hxy hxz hyz hw hw']

theorem common_entry {i : J} (hi : x i ∈ space (ZMod 2) y) : x i = y i := by
  have he := h.same_expansion hn hd hxy hxz hyz (in_space _ x i) hi
  simpa [h.diag] using he

theorem same_differences {i j : J} (hi : x i ∉ space (ZMod 2) y)
    (hj : x j ∉ space (ZMod 2) y) : x i - y i = x j - y j := by
  have he := h.same_expansion hn hd hxy hxz hyz
    ((space _ x).sub_mem (in_space _ x i) (in_space _ x j))
    (h.outside_sub hd (in_space _ x i) hi (in_space _ x j) hj)
  have ht : x i - x j = y i - y j := by
    simpa [sub_mul,map_sub,sub_smul,Finset.sum_sub_distrib,h.diag] using he
  rw [sub_eq_iff_eq_add.mp ht]
  abel

#print axioms coordinate_one
#print axioms matching_coordinates
#print axioms same_expansion
#print axioms common_entry
#print axioms same_differences

end BinarySubrank.Lists
