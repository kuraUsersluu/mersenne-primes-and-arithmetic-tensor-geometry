import Std

/-!
# Concentration in a difference of two multiplicity polynomials

Suppose H = K R, where K = (16-X)(32-X)(64-X)(128-X). In positive
degrees, the positive coefficients of H have small sum. We first locate
two of these coefficients just beyond the degree of R, then bound that
degree. For the first range of target multiplicities we give the four
possibilities explicitly. For the second range we isolate the case where
the coefficient of X^10 is large enough to require different orders.
-/

namespace FourShape

private structure Coefficients (r h : Int → Int) (l A M : Int) : Prop where
  pos : 1 ≤ l
  lead : r l ≠ 0
  constant : r 0 = 9 ∨ r 0 = 18
  neg : ∀ j, j < 0 → r j = 0
  high : ∀ j, l < j → r j = 0
  sum : ((List.range (l.toNat+1)).map (fun i : Nat => r i)).sum = 0
  mul : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4)
  mass : ∀ js : List Int, js.Nodup → -A ≤ (js.map r).sum ∧ (js.map r).sum ≤ A
  budget : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map h).sum ≤ M
  ranges : (A = 10 ∧ M = 360753) ∨ (A = 20 ∧ M = 348625)

namespace Coefficients
variable {r h : Int → Int} {l A M : Int} (c : Coefficients r h l A M)
include c

private theorem bound (j : Int) : -A ≤ r j ∧ r j ≤ A := by
  simpa using c.mass [j] (by simp)

private theorem one (j : Int) (hj : 0 < j) : h j ≤ M := by
  simpa using c.budget [j] (by simp) (by simp [hj])

private theorem two (j k : Int) (hj : 0 < j) (hk : 0 < k) (hne : j ≠ k) :
    h j + h k ≤ M := by
  apply Int.le_trans _ (c.budget [j,k] (by simp [hne]) (by simp [hj,hk]))
  simp

private theorem positive (j : Int) (hj : 0 < j) : r j ≤ 2 := by
  have b1 := c.bound (j-1)
  have b2 := c.bound (j-2)
  have b3 := c.bound (j-3)
  have b4 := c.bound (j-4)
  have h1 := c.one j hj
  rw [c.mul] at h1
  have := c.ranges
  omega

private theorem nonpositive (j : Int) (hj : 2 ≤ j) : r j ≤ 0 := by
  have b1 := c.positive (j-1) (by omega)
  have b2 := c.bound (j-2)
  have b3 := c.bound (j-3)
  have b4 := c.bound (j-4)
  have h1 := c.one j (by omega)
  rw [c.mul] at h1
  have := c.ranges
  omega

private theorem high_one :
    h (l+1) = -491520 * r l + 17920 * r (l-1) - 240 * r (l-2) + r (l-3) := by
  rw [c.mul, c.high (l+1) (by omega), show l+1-1 = l by omega,
      show l+1-2 = l-1 by omega, show l+1-3 = l-2 by omega, show l+1-4 = l-3 by omega]
  omega

private theorem high_three : h (l+3) = -240 * r l + r (l-1) := by
  rw [c.mul, c.high (l+3) (by omega), c.high (l+3-1) (by omega),
      c.high (l+3-2) (by omega), show l+3-3 = l by omega, show l+3-4 = l-1 by omega]
  omega

private theorem sum_one (hl : l = 1) : r 0 + r 1 = 0 := by
  have s := c.sum
  rw [hl, show List.range ((1:Int).toNat+1) = [0,1] by decide] at s
  simpa using s

private theorem sum_two (hl : l = 2) : r 0 + (r 1 + r 2) = 0 := by
  have s := c.sum
  rw [hl, show List.range ((2:Int).toNat+1) = [0,1,2] by decide] at s
  simpa using s

/-- The first two upper bounds at the end of the coefficient sequence
leave just one possible pair of leading coefficients in R. -/
private theorem leading : 2 ≤ l ∧ r l = -1 ∧ r (l-1) = -8 := by
  have hl := c.pos
  have hr0 := c.constant
  have he : r l ≤ -1 := by
    have := c.lead
    by_cases h1 : l = 1
    · have hs := c.sum_one h1
      rw [h1]
      omega
    have := c.nonpositive l (by omega)
    omega
  have b1 := c.bound (l-1)
  have b2 := c.bound (l-2)
  have b3 := c.bound (l-3)
  have hm := c.ranges
  have ht := c.one (l+1) (by omega)
  have hh := c.high_one
  have hend : r l = -1 := by omega
  have hprev : r (l-1) ≤ -8 := by omega
  have hl2 : 2 ≤ l := by
    by_cases h1 : l = 1
    · rw [show l-1 = 0 by omega] at hprev
      omega
    omega
  refine ⟨hl2,hend,?_⟩
  by_cases h9 : r (l-1) ≤ -9
  · have hlow := (c.mass [l,l-1,l-2] (by simp; omega)).1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at hlow
    have hmin : -10 ≤ r (l-2) := by omega
    have b4 := c.bound (l-4)
    have hlast := c.mul l
    have hs := c.two l (l+1) (by omega) (by omega) (by omega)
    omega
  omega

private theorem large_terms :
    346000 ≤ h (l+1) ∧ h (l+3) = 232 ∧
      h (l+1) = 348160 - 240 * r (l-2) + r (l-3) := by
  obtain ⟨hl,he,ht⟩ := c.leading
  have h1 := c.high_one
  have h3 := c.high_three
  have hh := c.ranges
  by_cases h2 : l = 2
  · have s := c.sum_two h2
    rw [show l-2 = 0 by omega, c.neg (l-3) (by omega)] at h1
    rw [show l-1 = 1 by omega] at ht
    rw [h2] at he
    rw [h2] at h1 h3 ⊢
    change h 3 = -491520 * r 2 + 17920 * r 1 - 240 * r 0 + 0 at h1
    change h 5 = -240 * r 2 + r 1 at h3
    rw [show (2:Int)-2 = 0 by decide, c.neg (2-3) (by decide),
        show (2:Int)+1 = 3 by decide, show (2:Int)+3 = 5 by decide]
    omega
  have hpos := c.positive (l-2) (by omega)
  have hlow := c.bound (l-3)
  omega

private theorem outside (j : Int) (hj : 0 < j) (hle : j ≤ l) :
    h j ≤ M - 346000 := by
  have ht := c.large_terms.1
  have hh := c.two j (l+1) hj (by omega) (by omega)
  omega

/-- A negative coefficient cannot be followed by a zero before the end. -/
private theorem follow (j : Int) (hj : 2 ≤ j) (hl : j < l) (hr : r j < 0) :
    r (j+1) < 0 := by
  have ht := c.outside (j+1) (by omega) (by omega)
  rw [c.mul,show j+1-1 = j by omega,show j+1-2 = j-1 by omega,
    show j+1-3 = j-2 by omega,show j+1-4 = j-3 by omega] at ht
  have hm := c.ranges
  have b1 := c.bound (j-1)
  have b2 := c.bound (j-2)
  have b3 := c.bound (j-3)
  omega

private theorem h2 :
    h 2 = 4194304 * r 2 - 491520 * r 1 + 17920 * r 0 := by
  rw [c.mul, c.neg (2-3) (by decide), c.neg (2-4) (by decide)]
  change 4194304 * r 2 - 491520 * r 1 + 17920 * r 0 - 240 * 0 + 0 = _
  omega

private theorem h3 :
    h 3 = 4194304 * r 3 - 491520 * r 2 + 17920 * r 1 - 240 * r 0 := by
  rw [c.mul, c.neg (3-4) (by decide)]
  change 4194304 * r 3 - 491520 * r 2 + 17920 * r 1 - 240 * r 0 + 0 = _
  omega

/-- If R has only ten negative units, two consecutive negative
coefficients away from the last two would exceed that total. -/
private theorem small_degree (ha : A = 10) (hr0 : r 0 = 9) : l ≤ 5 := by
  by_cases hl : l ≤ 5
  · exact hl
  obtain ⟨_,he,ht⟩ := c.leading
  have early (j : Int) (hj : 2 ≤ j) (hu : j ≤ 3) : r j = 0 := by
    have h0 := c.nonpositive j hj
    by_cases hz : r j = 0
    · exact hz
    have hn := c.follow j hj (by omega) (by omega)
    have hb := (c.mass [j,j+1,l-1,l] (by simp; omega)).1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at hb
    omega
  have hu2 := c.outside 2 (by decide) (by omega)
  have hu3 := c.outside 3 (by decide) (by omega)
  rw [c.h2, early 2 (by decide) (by decide)] at hu2
  rw [c.h3, early 2 (by decide) (by decide), early 3 (by decide) (by decide)] at hu3
  have := c.ranges
  omega

private theorem pattern_small (ha : A = 10) (hr0 : r 0 = 9) :
    (l=2 ∧ h (l+1)=346000) ∨ (l=3 ∧ h (l+1)=348169) ∨
    (l=4 ∧ h (l+1)=348401) ∨ (l=5 ∧ h (l+1)=348400) := by
  have hlu := c.small_degree ha hr0
  obtain ⟨hl,he,ht⟩ := c.leading
  have hm := c.large_terms.2.2
  have hs := c.sum
  have h2 := c.nonpositive 2 (by decide)
  have h3 := c.nonpositive 3 (by decide)
  have hu2 := c.outside 2 (by decide) hl
  have h1 := c.bound 1
  have hmul := c.mul 1
  have h11 := c.one 1 (by decide)
  have hb := c.ranges
  rw [c.h2] at hu2
  rw [show (1:Int)-1 = 0 by decide, c.neg (1-2) (by decide),
    c.neg (1-3) (by decide), c.neg (1-4) (by decide)] at hmul
  have hb1 : r 1 ≤ 1 := by omega
  have hc : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases hc with h | h | h | h
  · left
    rw [h] at hm ⊢
    rw [show (2:Int)-2 = 0 by decide,c.neg (2-3) (by decide)] at hm
    omega
  · right; left
    rw [h] at hs he ht hm ⊢
    rw [show List.range ((3:Int).toNat+1) = [0,1,2,3] by decide] at hs
    simp at hs
    rw [show (3:Int)-1 = 2 by decide] at ht
    rw [show (3:Int)-2 = 1 by decide,show (3:Int)-3 = 0 by decide] at hm
    omega
  · right; right; left
    rw [h] at hs he ht hm ⊢
    rw [show List.range ((4:Int).toNat+1) = [0,1,2,3,4] by decide] at hs
    simp at hs
    rw [show (4:Int)-1 = 3 by decide] at ht
    rw [show (4:Int)-2 = 2 by decide,show (4:Int)-3 = 1 by decide] at hm
    omega
  · right; right; right
    have hn : r 3 < 0 := by
      by_cases hneg : r 2 < 0
      · have hf := c.follow 2 (by decide) (by omega) hneg
        exact hf
      have hu3 := c.outside 3 (by decide) (by omega)
      rw [c.h3] at hu3
      omega
    rw [h] at hs he ht hm ⊢
    rw [show List.range ((5:Int).toNat+1) = [0,1,2,3,4,5] by decide] at hs
    simp at hs
    rw [show (5:Int)-1 = 4 by decide] at ht
    rw [show (5:Int)-2 = 3 by decide,show (5:Int)-3 = 2 by decide] at hm
    omega

/-- With the smaller upper bound on the positive part of H, every
coefficient of R from degree three to the last is negative. -/
private theorem negative_after_two (hb : M = 348625) (j : Int)
    (hj : 3 ≤ j) (hu : j ≤ l) : r j < 0 := by
  have first : r 3 < 0 := by
    by_cases hneg : r 2 < 0
    · exact c.follow 2 (by decide) (by omega) hneg
    have hu2 := c.outside 2 (by decide) (by omega)
    have hu3 := c.outside 3 (by decide) (by omega)
    have hh := c.constant
    have h2 := c.nonpositive 2 (by decide)
    rw [c.h2] at hu2
    rw [c.h3] at hu3
    omega
  have step (n : Nat) (hn : (n:Int)+3 ≤ l) : r (n+3) < 0 := by
    induction n with
    | zero => exact first
    | succ n ih =>
      rw [show ((n+1:Nat):Int)+3 = (n:Int)+3+1 by omega]
      exact c.follow (n+3) (by omega) (by omega) (ih (by omega))
  rw [show j = ((j-3).toNat:Int)+3 by omega]
  exact step _ (by omega)

/-- Four terms at the end of R account for at least 17 negative
units when its degree is at least nine. Only three more can remain. -/
private theorem large_degree (ha : A = 20) (hb : M = 348625) :
    l ≤ 9 ∧ (l = 9 → h (l+1) = 348393) := by
  by_cases hl : l < 9
  · omega
  obtain ⟨_,he,ht⟩ := c.leading
  obtain ⟨_,h3,h1⟩ := c.large_terms
  have hn := c.two (l+1) (l+3) (by omega) (by omega) (by omega)
  have h2 := c.negative_after_two hb (l-2) (by omega) (by omega)
  have hm := c.bound (l-3)
  have hlast : r (l-2) = -1 ∧ r (l-3) ≤ -7 := by omega
  have n3 := c.negative_after_two hb 3 (by decide) (by omega)
  have n4 := c.negative_after_two hb 4 (by decide) (by omega)
  have n5 := c.negative_after_two hb 5 (by decide) (by omega)
  have hu : l ≤ 9 := by
    by_cases hu : l ≤ 9
    · exact hu
    have n6 := c.negative_after_two hb 6 (by decide) (by omega)
    have hm' := (c.mass [3,4,5,6,l-3,l-2,l-1,l] (by simp; omega)).1
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at hm'
    omega
  have hm' := (c.mass [3,4,5,l-3,l-2,l-1,l] (by simp; omega)).1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at hm'
  omega

end Coefficients

/-- For the first range of targets, there are four possible degrees
for the large positive coefficient. Its value is given in each case. -/
theorem small (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 9) (hneg : ∀ j, j < 0 → r j = 0) (hhigh : ∀ j, l < j → r j = 0)
    (hsum : ((List.range (l.toNat+1)).map (fun i : Nat => r i)).sum = 0)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hr : ∀ js : List Int, js.Nodup → -10 ≤ (js.map r).sum ∧ (js.map r).sum ≤ 10)
    (hh : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map h).sum ≤ 360753) :
    ∃ d : Int, 3 ≤ d ∧ d ≤ 6 ∧ h (d+2) = 232 ∧
      ((d = 3 ∧ h d = 346000) ∨ (d = 4 ∧ h d = 348169) ∨
       (d = 5 ∧ h d = 348401) ∨ (d = 6 ∧ h d = 348400)) := by
  have c : Coefficients r h l 10 360753 :=
    ⟨hl,hrl,Or.inl hr0,hneg,hhigh,hsum,hlin,hr,hh,by decide⟩
  have hc := c.pattern_small rfl hr0
  have ht := c.large_terms.2.1
  refine ⟨l+1,by omega,by omega,?_,by omega⟩
  rw [show l+1+2 = l+3 by omega,ht]

/-- For the second range of targets, d = 10 can occur only if
the two coefficients in degrees ten and twelve exhaust the budget. -/
theorem large (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 9 ∨ r 0 = 18) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0)
    (hsum : ((List.range (l.toNat+1)).map (fun i : Nat => r i)).sum = 0)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hr : ∀ js : List Int, js.Nodup → -20 ≤ (js.map r).sum ∧ (js.map r).sum ≤ 20)
    (hh : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map h).sum ≤ 348625) :
    ∃ d : Int, 3 ≤ d ∧ d ≤ 10 ∧ h (d+2) = 232 ∧ 346000 ≤ h d ∧
      (d = 10 → h d = 348393) := by
  have c : Coefficients r h l 20 348625 :=
    ⟨hl,hrl,hr0,hneg,hhigh,hsum,hlin,hr,hh,by decide⟩
  have hl2 := c.leading.1
  have hu := c.large_degree rfl rfl
  obtain ⟨hd,ht,_⟩ := c.large_terms
  refine ⟨l+1,by omega,by omega,?_,hd,by omega⟩
  rw [show l+1+2 = l+3 by omega,ht]

#print axioms small
#print axioms large
end FourShape
