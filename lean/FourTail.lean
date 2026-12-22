import Std

/-!
# An integer polynomial whose negative coefficients form a final interval

Write Sₖ for the sum through degree k. If aₖ is nonnegative and k < m,
then every earlier coefficient is nonnegative. Otherwise all the remaining
coefficients before the leading term are negative. In both cases
Sₖ ≥ m − k − 2. Summation by parts now compares a₀ with 2(m − 1).
-/

namespace FourTail

private def partialSum (a : Int → Int) (k : Nat) : Int :=
  ((List.range (k+1)).map (fun i : Nat => a i)).sum

private theorem partialSum_zero (a : Int → Int) : partialSum a 0 = a 0 := by
  simp [partialSum]

private theorem partialSum_succ (a : Int → Int) (k : Nat) :
    partialSum a (k+1) = partialSum a k + a (k+1) := by
  unfold partialSum
  rw [@List.range_succ (k+1), List.map_append, List.sum_append]
  simp

/-- The difference of consecutive values is 2^k (Sₖ − m + k + 2).
The value at m vanishes by the equations at 1 and 2. -/
private def remainder (a : Int → Int) (m : Int) (k : Nat) : Int :=
  ((List.range (k+1)).map (fun i : Nat => a i * (2:Int)^i)).sum -
    2^k * (partialSum a k - m + k)

private theorem difference (a : Int → Int) (m : Int) (k : Nat) :
    remainder a m k - remainder a m (k+1) =
      2^k * (partialSum a k - m + k + 2) := by
  unfold remainder
  rw [@List.range_succ (k+1), List.map_append, List.sum_append, partialSum_succ]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.add_zero, Int.natCast_succ, Int.pow_succ]
  grind


theorem bound (a : Int → Int) (m : Int) (hm : 2 ≤ m) (hupper : m ≤ 10)
    (h0 : 18 ≤ a 0) (hm1 : a m = 1)
    (h1 : ((List.range (m.toNat+1)).map (fun i : Nat => a i)).sum = 0)
    (h2 : ((List.range (m.toNat+1)).map (fun i : Nat => a i * (2:Int)^i)).sum = 0)
    (hf : ∀ j : Int, 1 ≤ j → j+1 < m → a j < 0 → a (j+1) < 0) :
    10 ≤ m ∧ (m = 10 → a 0 = 18 ∧ a 1 = -11 ∧ a 2 = -1) := by
  change partialSum a m.toNat = 0 at h1
  have nonneg (k : Nat) (hk : (k:Int) < m) (ha : 0 ≤ a k) : 18 ≤ partialSum a k := by
    induction k with
    | zero => simpa only [partialSum_zero] using h0
    | succ k ih =>
      rw [Int.natCast_succ] at ha
      have prev : 0 ≤ a k := by
        by_cases hz : k = 0
        · subst k
          exact Int.le_trans (by decide) h0
        · exact Int.le_of_not_gt (fun h => by
            have := hf k (by omega) (by omega) h
            omega)
      rw [partialSum_succ]
      have := ih (by omega) prev
      omega
  have last : partialSum a (m.toNat-1) = -1 := by
    have hs : partialSum a (m.toNat-1+1) = 0 := by
      rw [show m.toNat-1+1 = m.toNat by omega, h1]
    rw [partialSum_succ,show ((m.toNat-1:Nat):Int)+1 = m by omega,hm1] at hs
    omega
  -- A failure of the lower bound would propagate to the penultimate degree.
  have low (k : Nat) (hk : (k:Int) < m) : m-k-2 ≤ partialSum a k := by
    apply Int.le_of_not_gt
    intro lt
    have prop (j : Nat) (hkj : k ≤ j) (hj : (j:Int) < m) :
        partialSum a j < m-j-2 := by
      induction hkj with
      | refl => exact lt
      | @step j _ ih =>
        have prev := ih (by omega)
        have ha : a j < 0 := by
          by_cases hp : 0 ≤ a j
          · have := nonneg j (by omega) hp
            omega
          · omega
        have hj1 : 1 ≤ (j:Int) := by
          by_cases hz : j = 0
          · subst j
            change a 0 < 0 at ha
            omega
          · omega
        have hn := hf j hj1 (by omega) ha
        rw [partialSum_succ]
        omega
    have := prop (m.toNat-1) (by omega) (by omega)
    omega
  have mono (k l : Nat) (hkl : k ≤ l) (hl : (l:Int) ≤ m) :
      remainder a m l ≤ remainder a m k := by
    induction hkl with
    | refl => exact Int.le_refl _
    | @step j _ ih =>
      have hj := low j (by omega)
      have hs := difference a m j
      have pos : 0 ≤ (2:Int)^j * (partialSum a j - m + j + 2) :=
        Int.mul_nonneg (Int.pow_nonneg (by decide)) (by omega)
      have := ih (by omega)
      change remainder a m (j+1) ≤ remainder a m k
      omega
  have endval : remainder a m m.toNat = 0 := by
    unfold remainder
    rw [h1,h2,show (m.toNat:Int) = m by omega,show 0-m+m = 0 by omega]
    simp
  have start : remainder a m 0 = m := by
    simp [remainder,partialSum_zero]
    omega
  have first := difference a m 0
  rw [partialSum_zero] at first
  simp at first
  have hlast := mono 1 m.toNat (by omega) (by omega)
  have heq : m = 10 ∧ a 0 = 18 ∧ remainder a m 1 = 0 := by omega
  refine ⟨by omega,fun _ => ⟨heq.2.1,?_⟩⟩
  have mid (k : Nat) (hk : 1 ≤ k) (hl : (k:Int) ≤ m) : remainder a m k = 0 := by
    have := mono 1 k hk hl
    have := mono k m.toNat (by omega) (by omega)
    omega
  have hsecond := difference a m 1
  have hthird := difference a m 2
  rw [mid 1 (by decide) (by omega), mid 2 (by decide) (by omega)] at hsecond
  rw [mid 2 (by decide) (by omega), mid 3 (by decide) (by omega)] at hthird
  have s1 : partialSum a 1 = a 0 + a 1 := by
    rw [partialSum_succ a 0, partialSum_zero]
    rfl
  have s2 : partialSum a 2 = a 0 + a 1 + a 2 := by
    rw [partialSum_succ a 1, s1]
    rfl
  rw [s1] at hsecond
  rw [s2] at hthird
  simp at hsecond hthird
  omega

#print axioms bound

end FourTail
