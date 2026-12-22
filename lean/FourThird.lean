import FourWeights

/-!
# Order three at the concentration in degree three

The difference of two candidate multiplicity polynomials is T*A,
with T = (32-X)(64-X)(128-X). If order three gives the same answer,
then A(8) = 0. We rule this out using the coefficients at the last
three degrees of A.
-/

namespace FourThird

/-- The coefficient at j-1 cancels in b j + 64*b (j+1). -/
private theorem adjacent (a b : Int → Int) (ha : ∀ j, -306 ≤ a j ∧ a j ≤ 306)
    (hlin : ∀ j, b j = 262144 * a j - 14336 * a (j-1) + 224 * a (j-2) - a (j-3))
    (j : Int) :
    16777216*a (j+1) - 655360*a j - 161*306 ≤ b j + 64*b (j+1) := by
  have h2 := ha (j-2)
  have h3 := ha (j-3)
  rw [hlin, hlin, show j+1-1 = j by omega, show j+1-2 = j-1 by omega,
    show j+1-3 = j-2 by omega]
  omega

theorem exclude (a b f p : Int → Int) (m : Int) (hm : 2 ≤ m)
    (h0 : 0 < a 0 ∧ a 0 ≤ 279 ∧ 72 ∣ a 0) (ham : a m = 1)
    (han : ∀ j, 2 ≤ j → j < m → a j ≤ 0)
    (he1 : ((List.range (m.toNat+1)).map (fun i : Nat => a i)).sum = 0)
    (he8 : ((List.range (m.toNat+1)).map (fun i : Nat => a i * (8:Int)^i)).sum = 0)
    (hden : 7*a 0 ≤ (8:Int)^m.toNat-8)
    (ha : ∀ j, -306 ≤ a j ∧ a j ≤ 306)
    (hlin : ∀ j, b j = 262144 * a j - 14336 * a (j-1) + 224 * a (j-2) - a (j-3))
    (hb : ∀ j, 0 < j → b j ≤ p j)
    (hp : ∀ j, 0 < j → 0 ≤ p j)
    (hpm : ∀ j, 0 < j → p j ≤ 360753)
    (hform : ∀ j, p j = f j + (if j=m then 262144 else 0) -
      (if j=m+1 then 14336 else 0) + (if j=m+2 then 224 else 0) -
      (if j=m+3 then 1 else 0) - (if j=3 then 262144 else 0) +
      (if j=4 then 14336 else 0) - (if j=5 then 224 else 0) + (if j=6 then 1 else 0))
    (hf : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j) → (js.map f).sum ≤ 360753)
    (hf3 : 346000 ≤ f 3) (hf5 : 232 ≤ f 5) : False := by
  have h72 : 72 ≤ a 0 ∧ a 0 ≤ 216 := by omega
  have hm3 : 3 ≤ m := by
    by_cases eq : m = 2
    · rw [eq,show (8:Int)^(2:Int).toNat = 64 by decide] at hden
      omega
    omega
  -- Degree three forces a large coefficient at degree two.
  by_cases h3 : m = 3
  · subst m
    change a 0 + (a 1 + (a 2 + (a 3 + 0))) = 0 at he1
    change a 0 * 1 + (a 1 * 8 + (a 2 * 64 + (a 3 * 512 + 0))) = 0 at he8
    have h2 := han 2 (by decide) (by decide)
    have hl := hlin 2
    rw [show (2:Int)-1 = 1 by decide, show (2:Int)-2 = 0 by decide,
      show (2:Int)-3 = -1 by decide] at hl
    have ht := ha (-1)
    have hu := hb 2 (by decide)
    have hv := hpm 2 (by decide)
    omega
  -- Degree four spends at least 14560 entries at degree five in f.
  by_cases h4 : m = 4
  · subst m
    have h5 := hform 5
    have h3' := hform 3
    have h4' := hform 4
    simp at h5 h3' h4'
    have hz := hp 5 (by decide)
    have h35 := hf [3,5] (by decide) (by simp)
    have h345 := hf [3,4,5] (by decide) (by simp)
    simp at h35 h345
    have hpb := hb 3 (by decide)
    have hpc := hb 4 (by decide)
    have hl : b 3 ≤ 84049 ∧ b 4 ≤ 276673 := by omega
    have hj := adjacent a b ha hlin 3
    rw [show (3:Int)+1 = 4 by decide] at hj
    have hu : -1 ≤ a 3 := by omega
    change a 0 + (a 1 + (a 2 + (a 3 + (a 4 + 0)))) = 0 at he1
    change a 0 * 1 + (a 1 * 8 + (a 2 * 64 + (a 3 * 512 + (a 4 * 4096 + 0)))) = 0 at he8
    have hx : a 2 ≤ -37 := by omega
    have hlin3 := hlin 3
    rw [show (3:Int)-1 = 2 by decide, show (3:Int)-2 = 1 by decide,
      show (3:Int)-3 = 0 by decide] at hlin3
    have h1 := ha 1
    omega
  -- For m at least five, degree m+1 is distinct from degrees three and five.
  -- Reserving 14335 entries there leaves at most 418 outside these
  -- two compulsory contributions of 346000 and 14335.
  have hm5 : 5 ≤ m := by omega
  have hlast : 14335 ≤ f (m+1) := by
    have h := hform (m+1)
    have ht := hp (m+1) (by omega)
    rw [if_neg (show m+1 ≠ m by omega), if_pos rfl,
      if_neg (show m+1 ≠ m+2 by omega), if_neg (show m+1 ≠ m+3 by omega),
      if_neg (show m+1 ≠ 3 by omega), if_neg (show m+1 ≠ 4 by omega),
      if_neg (show m+1 ≠ 5 by omega)] at h
    split at h <;> omega
  have small (j : Int) (hj : 4 ≤ j) (hj' : j ≤ m) : f j ≤ 418 := by
    have ht := hf [3,j,m+1] (by simp; omega) (by simp; omega)
    simp at ht
    omega
  have small4 : f 4 ≤ 186 := by
    have ht := hf [3,4,5,m+1] (by simp; omega) (by simp; omega)
    simp at ht
    omega
  have main : b m ≤ 262900 := by
    have hf' := small m (by omega) (by omega)
    have ht := hb m (by omega)
    have h := hform m
    rw [if_pos rfl, if_neg (show m ≠ m+1 by omega), if_neg (show m ≠ m+2 by omega),
      if_neg (show m ≠ m+3 by omega), if_neg (show m ≠ 3 by omega),
      if_neg (show m ≠ 4 by omega)] at h
    split at h <;> split at h <;> omega
  have low (j : Int) (hj : 3 ≤ j) (hj' : j < m) :
      b j ≤ if j = 3 then 98833 else 14753 := by
    have ht := hb j (by omega)
    have h := hform j
    rw [if_neg (show j ≠ m by omega), if_neg (show j ≠ m+1 by omega),
      if_neg (show j ≠ m+2 by omega), if_neg (show j ≠ m+3 by omega)] at h
    by_cases eq : j = 3
    · subst j
      have hf' := hf [3] (by decide) (by simp)
      simp at hf' h ⊢
      omega
    rw [if_neg eq] at h ⊢
    by_cases eq4 : j = 4
    · subst j
      simp at h
      omega
    have hf' := small j (by omega) (by omega)
    rw [if_neg eq4] at h
    split at h <;> split at h <;> omega
  -- Two adjacent inequalities control the last coefficients before m.
  have hprev := low (m-1) (by omega) (by omega)
  rw [if_neg (show m-1 ≠ 3 by omega)] at hprev
  have h1 : a (m-1) = 0 := by
    have hj := adjacent a b ha hlin (m-1)
    rw [show m-1+1 = m by omega] at hj
    have := han (m-1) (by omega) (by omega)
    omega
  have h2 : -1 ≤ a (m-2) := by
    have hj := adjacent a b ha hlin (m-2)
    rw [show m-2+1 = m-1 by omega] at hj
    have hx := low (m-2) (by omega) (by omega)
    split at hx <;> omega
  have hpos := FourWeights.eight a m hm5 (fun j => (ha j).1) ham h1 h2
  omega

#print axioms exclude
end FourThird
