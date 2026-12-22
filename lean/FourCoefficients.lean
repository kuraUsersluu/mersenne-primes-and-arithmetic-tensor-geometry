import Std

/-!
# Coefficients for the four orders 4, 5, 6 and 7

Write H = (16-X)(32-X)(64-X)(128-X) R and extend both coefficient
sequences by zero to negative indices. With r 0 = 9, the constant
coefficient of H is 37,748,736. At positive mass 38,094,968 the
remaining 346,232 must occur in degrees three and five.
-/

namespace FourCoefficients

theorem equality (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 9) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0) (hlast : l = 1 → r 1 = -9)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hsingle : ∀ j, 0 < j → -38094968 ≤ h j ∧ h j ≤ 346232)
    (htwo : ∀ j k, 0 < j → 0 < k → j ≠ k → h j + h k ≤ 346232) :
    l = 2 ∧ r 1 = -8 ∧ r 2 = -1 := by
  -- The four earlier coefficients contribute at most 5,096,810 in absolute value.
  have bounds (n : Nat) (j : Int) (hj : j ≤ n) :
      -10 ≤ r j ∧ r j ≤ 10 ∧ (0 < j → r j ≤ 1) := by
    induction n generalizing j with
    | zero =>
      by_cases h0 : j < 0
      · rw [hneg j h0]
        omega
      rw [show j = 0 by omega, hr0]
      omega
    | succ n ih =>
      by_cases hn : j ≤ n
      · exact ih j hn
      have h1 := ih (j-1) (by omega)
      have h2 := ih (j-2) (by omega)
      have h3 := ih (j-3) (by omega)
      have h4 := ih (j-4) (by omega)
      have he := hlin j
      have ht := hsingle j (by omega)
      omega
  have small (j : Int) := bounds j.toNat j (by omega)
  have last : r l ≤ -1 := by
    by_cases hl1 : l = 1
    · rw [hl1, hlast hl1]
      decide
    have h1 := (small (l-1)).2.2 (by omega)
    have h2 := small (l-2)
    have h3 := small (l-3)
    have h4 := small (l-4)
    have he := hlin l
    have ht := hsingle l (by omega)
    omega
  -- Inspect the coefficients in degrees l+1 and l+3.
  have h1 : h (l+1) = -491520 * r l + 17920 * r (l-1) - 240 * r (l-2) + r (l-3) := by
    rw [hlin, hhigh (l+1) (by omega), show l+1-1 = l by omega,
      show l+1-2 = l-1 by omega, show l+1-3 = l-2 by omega, show l+1-4 = l-3 by omega]
    omega
  have h3 : h (l+3) = -240 * r l + r (l-1) := by
    rw [hlin, hhigh (l+3) (by omega), hhigh (l+3-1) (by omega),
      hhigh (l+3-2) (by omega), show l+3-3 = l by omega, show l+3-4 = l-1 by omega]
    omega
  have b1 := small (l-1)
  have b2 := small (l-2)
  have b3 := small (l-3)
  by_cases hprev : -8 ≤ r (l-1)
  · have ht := htwo (l+1) (l+3) (by omega) (by omega) (by omega)
    have hl2 : l = 2 := by
      by_cases hl1 : l = 1
      · have h0 := hlast hl1
        rw [← hl1] at h0
        omega
      omega
    rw [show l-2 = 0 by omega, hr0, hneg (l-3) (by omega)] at h1
    rw [show l-1 = 1 by omega] at hprev h1 h3
    rw [hl2] at h1 h3 ht last
    omega
  · have ht := hsingle (l+1) (by omega)
    have hlow : 309910 ≤ h (l+1) := by omega
    have hlast' : r l = -1 := by omega
    have he := hlin l
    have b4 := small (l-4)
    have hlow' : 47766 ≤ h l := by omega
    have hh := htwo l (l+1) (by omega) (by omega) (by omega)
    omega

theorem impossible (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 9) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0) (hlast : l = 1 → r 1 = -9)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hsingle : ∀ j, 0 < j → -38094968 < h j ∧ h j < 346232)
    (htwo : ∀ j k, 0 < j → 0 < k → j ≠ k → h j + h k < 346232) : False := by
  obtain ⟨hl2,hr1,hr2⟩ := equality r h l hl hrl hr0 hneg hhigh hlast hlin
    (fun j hj => ⟨Int.le_of_lt (hsingle j hj).1, Int.le_of_lt (hsingle j hj).2⟩)
    (fun j k hj hk hne => Int.le_of_lt (htwo j k hj hk hne))
  have h3 : h 3 = 346000 := by
    rw [hlin, hhigh 3 (by omega)]
    change 4194304 * 0 - 491520 * r 2 + 17920 * r 1 - 240 * r 0 + r (-1) = 346000
    rw [hr2,hr1,hr0,hneg (-1) (by decide)]
    decide
  have h5 : h 5 = 232 := by
    rw [hlin, hhigh 5 (by omega), hhigh (5-1) (by omega), hhigh (5-2) (by omega)]
    change 4194304 * 0 - 491520 * 0 + 17920 * 0 - 240 * r 2 + r 1 = 232
    rw [hr2,hr1]
    decide
  have ht := htwo 3 5 (by decide) (by decide) (by decide)
  omega

#print axioms equality
#print axioms impossible
end FourCoefficients
