import Std

/-!
# Lower bounds for two more ranges of target multiplicities

The difference H = K R uses K = (16-X)(32-X)(64-X)(128-X).
The last three coefficients of R are forced by the small positive
mass of H away from degree zero. The fourth and fifth coefficients
then distinguish the two thresholds.
-/

namespace FourHigher

private theorem exclude (r h : Int → Int) (l A M : Int) (hl : 1 ≤ l)
    (hrl : r l ≠ 0) (hr0 : 0 < r 0) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0)
    (hsum : ((List.range (l.toNat+1)).map (fun i : Nat => r i)).sum = 0)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hr : ∀ js : List Int, js.Nodup → -A ≤ (js.map r).sum ∧ (js.map r).sum ≤ A)
    (hh : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map h).sum ≤ M)
    (ranges : (A = 30 ∧ M = 333583) ∨ (A = 40 ∧ M = 333576)) : False := by
  have hA : A ≤ 40 := by omega
  have hM : M ≤ 333583 := by omega
  have bound (j : Int) : -40 ≤ r j ∧ r j ≤ 40 := by
    by_cases hj : j < 0
    · rw [hneg j hj]; omega
    have ht := hr [j] (by simp)
    simp at ht
    omega
  have single (j : Int) (hj : 0 < j) : h j ≤ M := by
    simpa using hh [j] (by simp) (by simp [hj])
  have early (j : Int) (hj : 0 < j) : r j ≤ 4 := by
    have b1 := bound (j-1)
    have b2 := bound (j-2)
    have b3 := bound (j-3)
    have b4 := bound (j-4)
    have ht := single j hj
    rw [hlin] at ht
    omega
  have last : r l < 0 := by
    by_cases hs : l = 1
    · rw [hs, show List.range ((1:Int).toNat+1) = [0,1] by decide] at hsum
      simp at hsum
      rw [hs]
      omega
    have b1 := early (l-1) (by omega)
    have b2 := bound (l-2)
    have b3 := bound (l-3)
    have b4 := bound (l-4)
    have ht := single l hl
    rw [hlin] at ht
    omega
  have ht1 : h (l+1) = -491520 * r l + 17920 * r (l-1) - 240 * r (l-2) + r (l-3) := by
    rw [hlin,hhigh (l+1) (by omega),show l+1-1 = l by omega,
      show l+1-2 = l-1 by omega,show l+1-3 = l-2 by omega,show l+1-4 = l-3 by omega]
    omega
  have ht3 : h (l+3) = -240*r l + r (l-1) := by
    rw [hlin,hhigh (l+3) (by omega),hhigh (l+3-1) (by omega),
      hhigh (l+3-2) (by omega),show l+3-3 = l by omega,show l+3-4 = l-1 by omega]
    omega
  have ht01 : h l + h (l+1) = 3702784*r l - 473600*r (l-1) +
      17680*r (l-2) - 239*r (l-3) + r (l-4) := by
    rw [ht1, hlin]
    omega
  have single1 := single (l+1) (by omega)
  have pair01 : h l + h (l+1) ≤ M := by
    simpa using hh [l,l+1] (by simp; omega) (by simp; omega)
  have b1 := bound (l-1)
  have b2 := bound (l-2)
  have b3 := bound (l-3)
  have b4 := bound (l-4)
  -- If r l were at most -2, the bound on h (l+1) would force
  -- r (l-1) at most -36, violating the bound on the pair.
  have e0 : r l = -1 := by
    have hl2 : -2 ≤ r l := by omega
    by_cases he : r l = -2
    · have := show r (l-1) ≤ -36 by omega
      omega
    omega
  have tail3 := (hr [l,l-1,l-2] (by simp; omega)).1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at tail3
  have e1 : r (l-1) = -9 := by
    by_cases ht : r (l-1) ≤ -10
    · have := show -29 ≤ r (l-2) by omega
      omega
    omega
  have pair13 : h (l+1) + h (l+3) ≤ M := by
    simpa using hh [l+1,l+3] (by simp) (by simp; omega)
  have e2 : r (l-2) = -13 := by
    have := show r (l-2) ≤ -13 by omega
    omega
  have cost : h (l+1) + h (l+3) = 333591 + r (l-3) := by omega
  rcases ranges with ⟨h30,_⟩ | ⟨h40,_⟩
  · have tail4 := (hr [l,l-1,l-2,l-3] (by simp; omega)).1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at tail4
    omega
  · have tail5 := (hr [l,l-1,l-2,l-3,l-4] (by simp; omega)).1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at tail5
    have triple : h l + (h (l+1) + h (l+3)) ≤ M := by
      simpa using hh [l,l+1,l+3] (by simp; omega) (by simp; omega)
    have e3 : r (l-3) ≤ -15 := by omega
    have e4 : -17 - r (l-3) ≤ r (l-4) := by omega
    omega

/-- For a target below 4D, a difference requires at least 333584
entries away from degree zero on the side with the prescribed count. -/
theorem small (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 9 ∨ r 0 = 18 ∨ r 0 = 27) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0)
    (hsum : ((List.range (l.toNat+1)).map (fun i : Nat => r i)).sum = 0)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hr : ∀ js : List Int, js.Nodup → -30 ≤ (js.map r).sum ∧ (js.map r).sum ≤ 30)
    (hh : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map h).sum ≤ 333583) :
    False := exclude r h l 30 333583 hl hrl (by omega) hneg hhigh hsum hlin hr hh (by decide)

/-- For a target below 5D, allowing the additional constant term
36 in R reduces this lower bound by seven. -/
theorem large (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 9 ∨ r 0 = 18 ∨ r 0 = 27 ∨ r 0 = 36) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0)
    (hsum : ((List.range (l.toNat+1)).map (fun i : Nat => r i)).sum = 0)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hr : ∀ js : List Int, js.Nodup → -40 ≤ (js.map r).sum ∧ (js.map r).sum ≤ 40)
    (hh : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map h).sum ≤ 333576) :
    False := exclude r h l 40 333576 hl hrl (by omega) hneg hhigh hsum hlin hr hh (by decide)

#print axioms small
#print axioms large
end FourHigher
