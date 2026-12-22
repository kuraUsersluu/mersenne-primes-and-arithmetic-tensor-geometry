import AdaptiveDigits

/-!
# One input for all binary precision targets up to H

The multiset is fixed before the number of orders, the target precision,
the count bound, and the strategy. A different strategy may be used for
each promise about the count. The same input forces the required cost
for each of the two promises in the seven-order application.
-/

namespace PrecisionUniform
open PowerMoments PowerSamples PrecisionDecision AdaptiveDigits
open PrecisionMinimum hiding allocation

/-- An upper endpoint on U is only needed to give a matching strategy.
For necessity, the second count merely needs to lie in the allowed range. -/
theorem necessary (H t N : Nat) (hn : t + 12*2^(H-1) ≤ N) :
    ∃ F : Data, moment F 0 = N ∧ ones F = t ∧
      ∀ m h U : Nat, 3 ≤ h → h ≤ H → t + 9*2^(h-1) ≤ U →
        ∀ s : Nat → Tree m, Correct s t N U → enough m (allocation (s (t%36)) F) h := by
  obtain ⟨F,hF,ht,hp⟩ := PrecisionPair.uniform H t N hn
  refine ⟨F,hF,ht,?_⟩
  intro m h U hh hu hl s hs
  apply Classical.byContradiction
  intro hf
  obtain ⟨ys,hy,ho,ha⟩ := hp m h hu _ hf
  have hx := (hs F hF (by omega)).mpr ht
  have hr : ones ys % 36 = t % 36 := by
    have hd : 36 ∣ 9*2^(h-1) :=
      Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 2 (show 2 ≤ h-1 by omega))
    rw [ho,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
  rw [ht,follow _ _ _ ha,← hr] at hx
  have hy' := (hs ys hy (by omega)).mp hx
  have := Nat.two_pow_pos (h-1)
  omega

/-- Every correct strategy pays at least the stated minimum on this input.
When h is at least m, equality determines the final precision at each order. -/
theorem costs (H t N : Nat) (hn : t + 12*2^(H-1) ≤ N) :
    ∃ F : Data, moment F 0 = N ∧ ones F = t ∧
      ∀ m h U : Nat, 3 ≤ h → h ≤ H → t + 9*2^(h-1) ≤ U →
        ∀ s : Nat → Tree m, Correct s t N U →
          let b := allocation (s (t%36)) F
          h ≤ triangle m ∧ minimum m h ≤ cost m b ∧
            (m ≤ h → cost m b = minimum m h →
              ∀ i, 1 ≤ i → i ≤ m → b i = PrecisionMinimum.allocation m h i) := by
  obtain ⟨F,hF,ht,hp⟩ := necessary H t N hn
  refine ⟨F,hF,ht,?_⟩
  intro m h U hh hu hl s hs
  have he := hp m h U hh hu hl s hs
  exact ⟨feasible he,lower he,fun hm hc => unique hm he hc⟩

private theorem cost_seven (b : Nat → Nat) : cost 7 b = TotalPrecision.bits b := by
  simp [cost,TotalPrecision.bits]

/-- The witness with 31 ones works throughout both intervals for U.
At the optimal cost the precisions on this input are uniquely determined,
even if a strategy uses other precisions on other inputs. -/
theorem both :
    ∃ F : Data, moment F 0 = 203273679 ∧ ones F = 31 ∧
      (∀ U : Nat, 31 + 9*2^23 ≤ U → U < 31 + 9*2^24 →
        (∀ B : Nat, Budget 7 31 203273679 U B ↔ 96 ≤ B) ∧
        ∀ s : Nat → Tree 7, Correct s 31 203273679 U →
          let b := allocation (s 31) F
          96 ≤ cost 7 b ∧ (cost 7 b = 96 ↔
            [b 1,b 2,b 3,b 4,b 5,b 6,b 7] = [0,10,0,18,21,23,24])) ∧
      (∀ U : Nat, 31 + 9*2^24 ≤ U → U < 31 + 9*2^25 →
        (∀ B : Nat, Budget 7 31 203273679 U B ↔ 105 ≤ B) ∧
        ∀ s : Nat → Tree 7, Correct s 31 203273679 U →
          let b := allocation (s 31) F
          105 ≤ cost 7 b ∧ (cost 7 b = 105 ↔
            [b 1,b 2,b 3,b 4,b 5,b 6,b 7] = [0,0,15,19,22,24,25])) := by
  obtain ⟨F,hF,ht,hp⟩ := necessary 25 31 203273679 (by decide)
  refine ⟨F,hF,ht,?_,?_⟩
  · intro U hl hu
    refine ⟨fun B => minimum_24 U B hl hu,?_⟩
    intro s hs
    have he : enough 7 (allocation (s 31) F) 24 :=
      hp 7 24 U (by decide) (by decide) hl s hs
    dsimp only
    rw [cost_seven,← TotalPrecision.equality24]
    exact ⟨TotalPrecision.lower24 he,(and_iff_right he).symm⟩
  · intro U hl hu
    refine ⟨fun B => minimum_25 U B hl hu,?_⟩
    intro s hs
    have he : enough 7 (allocation (s 31) F) 25 :=
      hp 7 25 U (by decide) (by decide) hl s hs
    dsimp only
    rw [cost_seven,← TotalPrecision.equality25]
    exact ⟨TotalPrecision.lower25 he,(and_iff_right he).symm⟩

#print axioms necessary
#print axioms costs
#print axioms both
end PrecisionUniform
