import Std

/-!
# A coefficient bound for degrees five and six

The equations at 1 and 2 determine a₁ and a₂. For degree six the bounds on
individual coefficients leave one exceptional vector. Its coefficients b₃ and b₄ each fit
the bound, but their sum exceeds it.
-/

namespace FourShort

theorem short (a b : Int → Int) (m : Int)
    (hm : 5 ≤ m ∧ m ≤ 6) (h0 : 0 < a 0) (hd : 18 ∣ a 0)
    (ham : a m = 1) (han : ∀ j, 2 ≤ j → j < m → a j ≤ 0)
    (he1 : ((List.range (m.toNat+1)).map (fun i : Nat => a i)).sum = 0)
    (he2 : ((List.range (m.toNat+1)).map (fun i : Nat => a i * 2^i)).sum = 0)
    (hneg : ∀ j, j < 0 → a j = 0)
    (hlin : ∀ j, b j = 262144 * a j - 14336 * a (j-1) + 224 * a (j-2) - a (j-3))
    (hb : ∀ js : List Int, js.Nodup → (∀ j ∈ js, 0 < j ∧ j < m) → (js.map b).sum ≤ 12121) :
    False := by
  obtain ⟨s, hs⟩ := hd
  have hs1 : 1 ≤ s := by omega
  have ha2 := han 2 (by decide) (by omega)
  have ha3 := han 3 (by decide) (by omega)
  have ha4 := han 4 (by decide) (by omega)
  have b3 : b 3 = 262144 * a 3 - 14336 * a 2 + 224 * a 1 - a 0 := hlin 3
  have b4 : b 4 = 262144 * a 4 - 14336 * a 3 + 224 * a 2 - a 1 := hlin 4
  have hb3 : b 3 ≤ 12121 := by
    simpa using hb [3] (by simp) (by simp; omega)
  have hb4 : b 4 ≤ 12121 := by
    simpa using hb [4] (by simp) (by simp; omega)
  rcases show m = 5 ∨ m = 6 by omega with h | h
  · subst m
    rw [show List.range ((5:Int).toNat+1) = [0,1,2,3,4,5] by decide] at he1 he2
    simp at he1 he2
    have h5 : a 2 + 3 * a 3 + 7 * a 4 = 9 * s - 15 := by omega
    have hs5 : s = 1 := by omega
    have ha40 : a 4 = 0 := by omega
    have ha30 : a 3 = 0 := by omega
    omega
  · subst m
    rw [show List.range ((6:Int).toNat+1) = [0,1,2,3,4,5,6] by decide] at he1 he2
    simp at he1 he2
    have ha5 := han 5 (by decide) (by decide)
    have h6 : a 2 + 3 * a 3 + 7 * a 4 + 15 * a 5 = 9 * s - 31 := by omega
    have hs6 : s ≤ 3 := by omega
    have ha50 : a 5 = 0 ∨ a 5 = -1 := by omega
    have ha40 : a 4 = 0 := by
      rcases ha50 with h | h
      · have b5 : b 5 = 262144 * a 5 - 14336 * a 4 + 224 * a 3 - a 2 := hlin 5
        have hb5 : b 5 ≤ 12121 := by
          simpa using hb [5] (by simp) (by simp)
        have ha37 : -7 ≤ a 3 := by omega
        omega
      · have b2 : b 2 = 262144 * a 2 - 14336 * a 1 + 224 * a 0 - a (-1) := hlin 2
        rw [hneg (-1) (by decide)] at b2
        have hb2 : b 2 ≤ 12121 := by
          simpa using hb [2] (by simp) (by simp)
        omega
    have ha2' : a 2 = 9 * s - 31 - 3 * a 3 - 15 * a 5 := by omega
    have ha1' : a 1 = 30 - 27 * s + 2 * a 3 + 14 * a 5 := by omega
    have hb4' : b 4 = -15010 * a 3 + 2043 * s - 3374 * a 5 - 6974 := by omega
    have ha31 : a 3 ≤ -1 := by
      rcases ha50 with h | h
      · omega
      · have : s = 1 := by omega
        omega
    have honly : a 3 = -1 ∧ s = 1 ∧ a 5 = 0 := by omega
    have hb34 : b 3 + b 4 ≤ 12121 := by
      simpa using hb [3,4] (by simp) (by simp)
    omega

#print axioms short

end FourShort
