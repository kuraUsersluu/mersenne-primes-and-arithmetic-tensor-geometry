import AnchorEstimate
import AnchorCodeRates
import AnchorShorten
import HullTheorem

/-!
# Finite bounds for the ordinary binary subrank

Write d + 1 = 2n + c, avoiding subtraction at n = 0. For the bound
n ≤ 3c + 3 use the square estimate when the inputs are proportional.
For general weight estimates delete one coordinate. The remaining
diagonal has size n − 1 in the same field, so its excess is c + 2.
-/

namespace BinarySubrank

open Module BinaryAnchor BinaryHull
local notation "K" => ZMod 2

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] {n c r : ℕ}

namespace Ordinary

variable (h : Ordinary L n) (hd : finrank K L + 1 = 2*n+c)

include h hd

theorem excess_bound : n ≤ 3*c+3 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨X,Y,D,hD⟩ := h
    obtain ⟨Z,f,ht⟩ := of_maps (by omega) X Y D hD
    by_cases he : ∃ i j, ratio X Y i ≠ ratio X Y j
    · obtain ⟨i,j,hij⟩ := he
      exact ht.excess_bound (by omega) hij
    push Not at he
    obtain ⟨g,hs⟩ := ht.right_scale (ht.ratio_ne 0)
    have hx : X = scale (ratio X Y 0) Y := by
      apply equal_of_columns
      intro i
      rw [column_scale]
      exact (div_eq_iff (ht.swap.nonzero i)).mp (he i 0)
    rw [← hx] at hs
    have hc : Common L (m+1) := ⟨X,output g Z,hs.decode⟩
    have := hc.rate
    omega

/-- Any uniform code bound at length n − 2 and codimension at most
c + 2 gives a bound on every diagonal, without a condition on ratios. -/
theorem weight_estimate (hw : WeightBound (n-2) (c+2) r) : n ≤ 2*r+2*c+5 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ l =>
      by_cases hl : 2 ≤ l+1
      · obtain ⟨X,Y,D,hD⟩ := h
        obtain ⟨_,_,ht⟩ := of_maps (by omega) X Y D hD
        obtain ⟨_,_,_,_,hs,i,j,he⟩ := ht.shorten hl
        have hdim : finrank K L = 2*l+1+(c+2) := by omega
        have := hs.code_estimate hdim hw he
        omega
      omega

theorem block_bounds :
    33*n ≤ 14*finrank K L + 561 ∧ 85*n ≤ 36*finrank K L + 10531 := by
  constructor
  · by_cases hm : 14*(c+2)+5 ≤ 5*(n-2)
    · have hw : WeightBound (n-2) (c+2) ((2*(c+2)+257)/5) := by
        intro S hS
        obtain ⟨v,hv,hv0,hwt⟩ := light_word_238 S hm hS
        exact ⟨v,hv,hv0,by omega⟩
      have := h.weight_estimate hd hw
      omega
    omega
  · by_cases hm : 36*(c+2)+13 ≤ 13*(n-2)
    · have hw : WeightBound (n-2) (c+2) ((5*(c+2)+5205)/13) := by
        intro S hS
        obtain ⟨v,hv,hv0,hwt⟩ := light_word_1800 S hm hS
        exact ⟨v,hv,hv0,by omega⟩
      have := h.weight_estimate hd hw
      omega
    omega

#print axioms excess_bound
#print axioms weight_estimate
#print axioms block_bounds

end Ordinary

theorem subrank_bounds (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [FiniteDimensional K L] :
    7*subrank L ≤ 3*finrank K L + 6 ∧
    33*subrank L ≤ 14*finrank K L + 561 ∧
    85*subrank L ≤ 36*finrank K L + 10531 := by
  have h : Ordinary L (subrank L) := subrank_greatest.1
  have hb := h.degree_bound
  unfold degreeNeeded at hb
  have hd : finrank K L + 1 = 2*subrank L + (finrank K L + 1 - 2*subrank L) := by
    split_ifs at hb <;> omega
  have := h.excess_bound hd
  exact ⟨by omega, h.block_bounds hd⟩

#print axioms subrank_bounds

end BinarySubrank
