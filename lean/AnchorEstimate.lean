import AnchorDistances
import AnchorHamming
import AnchorCode

/-!
# A bound from the minimum distance of binary linear codes

If any two column ratios differ, at least one of the two other pairs
also has different ratios there. Apply the support bound at both of
these coordinates, with the first pair counted twice each time.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2

def WeightBound (m c r : ℕ) : Prop :=
  ∀ S : Submodule K (Fin m → K), m ≤ finrank K S + c →
    ∃ v ∈ S, v ≠ 0 ∧ (Finset.univ.filter fun i => v i ≠ 0).card ≤ r

theorem weight_bound {m c : ℕ} (hm : 3*c+3 ≤ m) :
    WeightBound m c ((c+3)/2) := by
  intro S hS
  obtain ⟨v,hv,hv0,hs⟩ := light_word S hm hS
  exact ⟨v,hv,hv0,by omega⟩

theorem weight_block {m c : ℕ} (a b l : ℕ)
    (hb : 0 < b) (hblk : 2^b ≤ Nat.choose a l)
    (hm : a*(c/b) + c%b + 1 ≤ m) :
    WeightBound m c (2*l*(c/b) + c%b + 1) :=
  fun S hS => light_word_block S a b l hb hblk hm hS

namespace Triple

variable {m c r : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {X Y Z : (Fin (m+1) → K) →ₗ[K] L} {f : L →ₗ[K] K}
  (h : Triple X Y Z f) (hd : finrank K L = 2*m+1+c) (hw : WeightBound m c r)

include h hd hw

theorem weighted_excess (i : Fin (m+1)) :
    m+1 + 2*excess Y Z i + excess X Y i ≤ 3*r + 3*c := by
  have h' := h.rescale (inv_ne_zero (h.nonzero i))
    (inv_ne_zero (h.swap.nonzero i)) (inv_ne_zero (h.cycle.cycle.nonzero i))
  have hl := h'.after_removal i (inv_mul_cancel₀ (h.nonzero i))
    (inv_mul_cancel₀ (h.swap.nonzero i)) (inv_mul_cancel₀ (h.cycle.cycle.nonzero i))
  obtain ⟨S,hS,hs⟩ := hl.hamming_bound hd
  obtain ⟨v,hv,hv0,hwt⟩ := hw S hS
  have he := hs v hv hv0
  dsimp only at he
  have h₁ := h.cycle.deletion_excess i
  have h₂ := h.deletion_excess i
  omega

theorem code_estimate {i j : Fin (m+1)} (he : ratio X Y i ≠ ratio X Y j) :
    m+1 ≤ 2*r+2*c := by
  have h₁ := h.sum_excess he
  rcases h.two_changes he with h₂|h₂
  · have h₃ := h.cycle.sum_excess h₂
    have hi := h.weighted_excess hd hw i
    have hj := h.weighted_excess hd hw j
    omega
  have h₃ := h.cycle.cycle.sum_excess h₂
  have hi := h.cycle.cycle.weighted_excess hd hw i
  have hj := h.cycle.cycle.weighted_excess hd hw j
  omega

omit hw in
theorem excess_bound {i j : Fin (m+1)} (he : ratio X Y i ≠ ratio X Y j) :
    m+1 ≤ 3*c+3 := by
  by_contra! hn
  have hb := h.code_estimate hd (weight_bound (by omega)) he
  omega

#print axioms weighted_excess
#print axioms code_estimate
#print axioms excess_bound

end Triple

#print axioms weight_bound
#print axioms weight_block

end BinaryAnchor
