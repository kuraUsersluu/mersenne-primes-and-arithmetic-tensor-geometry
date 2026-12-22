import PowerSamples

/-!
# Total precision in orders one through seven

The cost of an order is the number of digits read. A zero entry means
that the order can be omitted. The two profiles below describe every
successful choice, including choices with excess digits.
-/

namespace TotalPrecision
open PowerSamples PowerMoments

def bits (b : Nat → Nat) : Nat :=
  b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7

private theorem ceiling (m : Nat) (b : Nat → Nat) (h : Nat)
    (he : enough m b h) : h ≤ triangle m := by
  induction m generalizing b h with
  | zero => rw [enough] at he; omega
  | succ m ih =>
    rw [enough] at he
    rw [triangle]
    split at he <;> have := ih _ _ he <;> omega

/-- The next order must be used when the remaining ones cannot supply
the target even with exact observations. -/
private theorem required {m h : Nat} (ht : triangle m < h) (b : Nat → Nat) :
    enough (m+1) b h ↔
      h ≤ b (m+1) ∧ enough m (fun i => b i-i) (h-(m+1)) := by
  rw [enough]
  split
  · next hi => simp [hi]
  · next hi =>
    exact ⟨fun he => (Nat.not_le_of_gt ht (ceiling _ _ _ he)).elim,
      fun hv => (hi hv.1).elim⟩

/-- If either choice works at the next order the original test succeeds.
For the option of omitting an available order, use the recovery criterion. -/
private theorem either_order {m h : Nat} (b : Nat → Nat) :
    enough (m+1) b h ↔
      (h ≤ b (m+1) ∧ enough m (fun i => b i-i) (h-(m+1))) ∨ enough m b h := by
  constructor
  · rw [enough]
    split
    · next hi => exact fun e => Or.inl ⟨hi,e⟩
    · exact Or.inr
  · rintro (⟨hi,e⟩ | e)
    · rwa [enough, if_pos hi]
    · apply (criterion (q:=2) (by decide) (m+1) b h).mpr
      intro xs ys _ hs
      exact recovery (by decide : 2 ≤ 2) m b h e xs ys
        (fun i hi hj => hs i hi (by omega))

/-- Digit allocations for a target of 25. Orders 4 through 7 are necessary.
The remaining three digits of the target can use order 3 or orders 1 and 2. -/
theorem profile25 (b : Nat → Nat) :
    enough 7 b 25 ↔
      25 ≤ b 7 ∧ 24 ≤ b 6 ∧ 22 ≤ b 5 ∧ 19 ≤ b 4 ∧
      (15 ≤ b 3 ∨ (11 ≤ b 2 ∧ 6 ≤ b 1)) := by
  rw [required (m:=6) (h:=25) (by decide), required (m:=5) (h:=18) (by decide),
    required (m:=4) (h:=12) (by decide), required (m:=3) (h:=7) (by decide),
    either_order (m:=2) (h:=3), required (m:=1) (h:=3) (by decide),
    required (m:=0) (h:=1) (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceSub, enough_zero, and_true]
  omega

/-- Digit allocations for a target of 24. Orders 5 through 7 are necessary.
With order 4 either order 2 or order 3 suffices. Omitting order 4 forces
all three smaller orders. -/
theorem profile24 (b : Nat → Nat) :
    enough 7 b 24 ↔
      24 ≤ b 7 ∧ 23 ≤ b 6 ∧ 21 ≤ b 5 ∧
      ((18 ≤ b 4 ∧ (14 ≤ b 3 ∨ 10 ≤ b 2)) ∨ (15 ≤ b 3 ∧ 11 ≤ b 2 ∧ 6 ≤ b 1)) := by
  rw [required (m:=6) (h:=24) (by decide), required (m:=5) (h:=17) (by decide),
    required (m:=4) (h:=11) (by decide), either_order (m:=3) (h:=6),
    either_order (m:=2) (h:=2), required (m:=1) (h:=2) (by decide),
    required (m:=2) (h:=6) (by decide), required (m:=1) (h:=3) (by decide),
    required (m:=0) (h:=1) (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceSub, enough_zero, and_true]
  omega

theorem lower25 {b : Nat → Nat} (he : enough 7 b 25) : 105 ≤ bits b := by
  rw [profile25] at he
  unfold bits
  omega

theorem lower24 {b : Nat → Nat} (he : enough 7 b 24) : 96 ≤ bits b := by
  rw [profile24] at he
  unfold bits
  omega

theorem equality25 (b : Nat → Nat) :
    enough 7 b 25 ∧ bits b = 105 ↔
    [b 1,b 2,b 3,b 4,b 5,b 6,b 7] = [0,0,15,19,22,24,25] := by
  simp only [profile25, bits, List.cons.injEq, and_true]
  omega

theorem equality24 (b : Nat → Nat) :
    enough 7 b 24 ∧ bits b = 96 ↔
    [b 1,b 2,b 3,b 4,b 5,b 6,b 7] = [0,10,0,18,21,23,24] := by
  simp only [profile24, bits, List.cons.injEq, and_true]
  omega

theorem minimum25 : ∃ b, enough 7 b 25 ∧ bits b = 105 :=
  ⟨fun i => [0,0,0,15,19,22,24,25].getD i 0, (equality25 _).mpr rfl⟩

theorem minimum24 : ∃ b, enough 7 b 24 ∧ bits b = 96 :=
  ⟨fun i => [0,0,10,0,18,21,23,24].getD i 0, (equality24 _).mpr rfl⟩

#print axioms profile25
#print axioms profile24
#print axioms lower25
#print axioms lower24
#print axioms equality25
#print axioms equality24
#print axioms minimum25
#print axioms minimum24

end TotalPrecision
