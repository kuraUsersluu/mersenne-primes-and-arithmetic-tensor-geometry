import Std

/-!
# Coefficients for the exceptional choice of four orders

In the exceptional branch, a candidate with the prescribed constant
term has one of two coefficient lists after the first three replies.
A finite combination of three consecutive inequalities controls the
coefficients of its difference from a candidate giving the opposite answer.
-/

namespace FourExceptional

def base (j : Int) : Int :=
  (if j = 10 then 348393 else 0) + (if j = 12 then 232 else 0)

/-- These bounds hold for each of the two possible lists, with m
chosen as its least positive degree with a nonzero coefficient. -/
structure Profile (p : Int → Int) (m : Int) : Prop where
  position : m = 9 ∨ m = 10
  initial : ∀ j, 0 < j → j < m → p j = 0
  nine : p 9 ≤ 65536
  total : ∀ j, 0 < j → p j ≤ 348625
  above : ∀ j, 11 ≤ j → p j ≤ 6832
  degree : ∀ j, 13 < j → p j = 0
  twelve : p 12 ≤ 232 ∧ (m = 9 → p 12 ≤ 55)

theorem original (p : Int → Int) (h : ∀ j, 0 < j → p j = base j) :
    Profile p 10 := by
  refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hl
    rw [h j hj,base,if_neg (by omega),if_neg (by omega)]
    decide
  · rw [h 9 (by decide)]
    decide
  · intro j hj
    rw [h j hj,base]
    grind
  · intro j hj
    rw [h j (by omega),base,if_neg (by omega)]
    split <;> omega
  · intro j hj
    rw [h j (by omega),base,if_neg (by omega),if_neg (by omega)]
    decide
  · rw [h 12 (by decide)]
    decide

theorem shifted (p : Int → Int) (h : ∀ j, 0 < j →
    p j = (if j = 9 then 65536 else 0) + (if j = 10 then 276201 else 0) +
      (if j = 11 then 6832 else 0) + (if j = 12 then 55 else 0) + (if j = 13 then 1 else 0)) :
    Profile p 9 := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hl
    rw [h j hj, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    decide
  · rw [h 9 (by decide)]
    decide
  · intro j hj
    rw [h j hj]
    grind
  · intro j hj
    rw [h j (by omega),if_neg (by omega),if_neg (by omega)]
    grind
  · intro j hj
    rw [h j (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    decide
  · rw [h 12 (by decide)]
    decide

/-- The coefficient identities for P − Q = (16−X)(32−X)(128−X) A.
The last inequality comes from cancelling the common constant terms. -/
structure Difference (a b p : Int → Int) (m : Int) : Prop where
  shape : Profile p m
  constant : 18 ≤ a 0 ∧ a 0 < 1728
  neg : ∀ j, j < 0 → a j = 0
  mul : ∀ j, b j = 65536 * a j - 6656 * a (j-1) + 176 * a (j-2) - a (j-3)
  le : ∀ j, 0 < j → b j ≤ p j
  mass : ∀ j, -(65536 * a 0 + 348625) ≤ 58703 * a j ∧
              58703 * a j ≤ 65536 * a 0 + 348625

namespace Difference
variable {a b p : Int → Int} {m : Int} (c : Difference a b p m)
include c

private theorem rough (j : Int) : -2000 ≤ a j ∧ a j ≤ 2000 := by
  have := c.mass j
  have := c.constant
  omega

private theorem coarse (j : Int) (hj : 0 < j) : a j ≤ 220 := by
  have := c.le j hj
  have := c.shape.total j hj
  have := c.mul j
  have := c.rough (j-1)
  have := c.rough (j-2)
  have := c.rough (j-3)
  omega

private theorem second : 65536 * a 2 ≤ 500 * a 0 := by
  have hm := c.shape.position
  have h1 := c.le 1 (by decide)
  have h2 := c.le 2 (by decide)
  rw [c.shape.initial 1 (by decide) (by omega), c.mul,
    c.neg (1-2) (by decide), c.neg (1-3) (by decide)] at h1
  rw [c.shape.initial 2 (by decide) (by omega), c.mul,
    c.neg (2-3) (by decide)] at h2
  change 65536 * a 1 - 6656 * a 0 + 176 * 0 - 0 ≤ 0 at h1
  change 65536 * a 2 - 6656 * a 1 + 176 * a 0 - 0 ≤ 0 at h2
  omega

/-- These weights cancel the coefficients at j−1 and j−2. -/
private theorem combine (j : Int) :
    16384 * b j + 1664 * b (j-1) + 125 * b (j-2) =
      1073741824 * a j - 555520 * a (j-3) + 20336 * a (j-4) - 125 * a (j-5) := by
  rw [c.mul, c.mul, c.mul, show j-1-1 = j-2 by omega, show j-1-2 = j-3 by omega,
    show j-1-3 = j-4 by omega, show j-2-1 = j-3 by omega,
    show j-2-2 = j-4 by omega, show j-2-3 = j-5 by omega]
  omega

private theorem early (j : Int) (hl : 3 ≤ j) (hu : j < m) : a j ≤ 0 := by
  have h (i : Int) (hi : 0 < i) (hm : i < m) : b i ≤ 0 := by
    have hb := c.le i hi
    rw [c.shape.initial i hi hm] at hb
    exact hb
  have := h j (by omega) hu
  have := h (j-1) (by omega) (by omega)
  have := h (j-2) (by omega) (by omega)
  have : a (j-3) ≤ 1727 := by
    by_cases hj : j = 3
    · rw [show j-3 = 0 by omega]
      have := c.constant
      omega
    have := c.coarse (j-3) (by omega)
    omega
  have := c.rough (j-4)
  have := c.rough (j-5)
  have := c.combine j
  omega

private theorem nine : a 9 ≤ 1 := by
  have hm := c.shape.position
  have := c.shape.nine
  have := c.le 9 (by decide)
  have h8 := c.le 8 (by decide)
  have h7 := c.le 7 (by decide)
  rw [c.shape.initial 8 (by decide) (by omega)] at h8
  rw [c.shape.initial 7 (by decide) (by omega)] at h7
  have := c.coarse (9-3) (by decide)
  have := c.rough (9-4)
  have := c.rough (9-5)
  have := c.combine 9
  change b (9-1) ≤ 0 at h8
  change b (9-2) ≤ 0 at h7
  omega

theorem high (j : Int) (hj : 10 < j) : a j ≤ 0 := by
  have := c.le j (by omega)
  have := c.shape.above j (by omega)
  have := c.le (j-1) (by omega)
  have := c.shape.total (j-1) (by omega)
  have := c.le (j-2) (by omega)
  have := c.shape.total (j-2) (by omega)
  have := c.coarse (j-3) (by omega)
  have := c.rough (j-4)
  have := c.rough (j-5)
  have := c.combine j
  omega


private theorem tenth (hz : ∀ j, 10 < j → a j = 0) :
    a 10 ≤ 1 ∧ (m = 9 → a 10 ≤ 0) := by
  have ht := c.le 12 (by decide)
  rw [c.mul, hz 12 (by decide), hz (12-1) (by decide)] at ht
  change 65536 * 0 - 6656 * 0 + 176 * a 10 - a 9 ≤ p 12 at ht
  have := c.shape.twelve
  have := c.nine
  omega

omit c in
/-- Subtract twice the sum of the coefficients from the value at two. -/
private theorem balance
    (h1 : ((List.range 11).map (fun i : Nat => a i)).sum = 0)
    (h2 : ((List.range 11).map (fun i : Nat => a i * (2:Int)^i)).sum = 0) :
    a 0 = 2*a 2 + 6*a 3 + 14*a 4 + 30*a 5 + 62*a 6 + 126*a 7 + 254*a 8 +
      510*a 9 + 1022*a 10 := by
  rw [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide] at h1 h2
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h1 h2
  change a 0 + (a 1 + (a 2 + (a 3 + (a 4 + (a 5 + (a 6 + (a 7 + (a 8 +
    (a 9 + (a 10 + 0)))))))))) = 0 at h1
  change a 0 * 1 + (a 1 * 2 + (a 2 * 4 + (a 3 * 8 + (a 4 * 16 + (a 5 * 32 +
    (a 6 * 64 + (a 7 * 128 + (a 8 * 256 + (a 9 * 512 + (a 10 * 1024 + 0)))))))))) = 0 at h2
  omega

theorem leading (hz : ∀ j, 10 < j → a j = 0)
    (h1 : ((List.range 11).map (fun i : Nat => a i)).sum = 0)
    (h2 : ((List.range 11).map (fun i : Nat => a i * (2:Int)^i)).sum = 0) :
    a m = 1 ∧ (∀ j, m < j → a j = 0) ∧ a 0 ≤ 1048 := by
  have hm := c.shape.position
  have h0 := c.constant
  have h2' : a 2 ≤ 13 ∧ 2 * a 2 < a 0 := by
    have := c.second
    omega
  have h3 := c.early 3 (by decide) (by omega)
  have h4 := c.early 4 (by decide) (by omega)
  have h5 := c.early 5 (by decide) (by omega)
  have h6 := c.early 6 (by decide) (by omega)
  have h7 := c.early 7 (by decide) (by omega)
  have h8 := c.early 8 (by decide) (by omega)
  have h9 := c.nine
  have h10 := c.tenth hz
  have hb := balance h1 h2
  rcases hm with rfl | rfl
  · have he : a 10 = 0 := by omega
    refine ⟨by omega, ?_, by omega⟩
    intro j hj
    by_cases h : j = 10
    · exact h.symm ▸ he
    exact hz j (by omega)
  · have h9' := c.early 9 (by decide) (by decide)
    exact ⟨by omega, hz, by omega⟩

theorem follow (h0 : a 0 ≤ 1048) (j : Int) (hj : 1 ≤ j)
    (hu : j+1 < m) (hn : a j < 0) : a (j+1) < 0 := by
  have h := c.le j hj
  have h' := c.le (j+1) (by omega)
  rw [c.shape.initial j hj (by omega)] at h
  rw [c.shape.initial (j+1) (by omega) hu] at h'
  have he : 11 * b j + 416 * b (j+1) =
      27262976 * a (j+1) - 2048000 * a j + 1520 * a (j-2) - 11 * a (j-3) := by
    rw [c.mul, c.mul, show j+1-1 = j by omega, show j+1-2 = j-1 by omega,
      show j+1-3 = j-2 by omega]
    omega
  have := c.mass (j-2)
  have := c.mass (j-3)
  omega

theorem impossible (h0 : a 0 = 18) (h1 : a 1 = -11) (h2 : a 2 = -1) : False := by
  have hm := c.shape.position
  have hb := c.le 2 (by decide)
  rw [c.shape.initial 2 (by decide) (by omega),c.mul,c.neg (2-3) (by decide)] at hb
  change 65536 * a 2 - 6656 * a 1 + 176 * a 0 - 0 ≤ 0 at hb
  omega

end Difference

#print axioms original
#print axioms shifted
#print axioms Difference.high
#print axioms Difference.leading
#print axioms Difference.follow
#print axioms Difference.impossible

end FourExceptional
