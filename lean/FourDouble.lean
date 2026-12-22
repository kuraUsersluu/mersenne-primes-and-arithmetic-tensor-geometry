import Std

/-!
# Excluding a second multiple in four equal power sums

Let H = (16-X)(32-X)(64-X)(128-X)R. Here R has constant term 18,
so H has constant term 75,497,472. If it vanishes at 1, its positive
and negative masses agree. The proof uses bounds for only one or
two coefficients at a time.
-/

namespace FourDouble

theorem impossible (r h : Int → Int) (l : Int) (hl : 1 ≤ l) (hrl : r l ≠ 0)
    (hr0 : r 0 = 18) (hneg : ∀ j, j < 0 → r j = 0)
    (hhigh : ∀ j, l < j → r j = 0) (hlast : l = 1 → r 1 = -18)
    (hsecond : l = 2 → r 1 + r 2 = -18)
    (hlin : ∀ j, h j = 4194304 * r j - 491520 * r (j-1) +
      17920 * r (j-2) - 240 * r (j-3) + r (j-4))
    (hsingle : ∀ j, 0 < j → -75843704 ≤ h j ∧ h j ≤ 346232)
    (htwo : ∀ j k, 0 < j → 0 < k → j ≠ k →
      -75843704 ≤ h j + h k ∧ h j + h k ≤ 346232) : False := by
  have bounds (n : Nat) (j : Int) (hj : j ≤ n) :
      -20 ≤ r j ∧ r j ≤ 20 ∧ (0 < j → r j ≤ 2) := by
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
    by_cases h : l = 1
    · rw [h, hlast h]
      decide
    have h1 := (small (l-1)).2.2 (by omega)
    have h2 := small (l-2)
    have h3 := small (l-3)
    have h4 := small (l-4)
    have he := hlin l
    have ht := hsingle l (by omega)
    omega
  have tail : h (l+1) =
      -491520 * r l + 17920 * r (l-1) - 240 * r (l-2) + r (l-3) := by
    rw [hlin, hhigh (l+1) (by omega), show l+1-1 = l by omega,
      show l+1-2 = l-1 by omega, show l+1-3 = l-2 by omega, show l+1-4 = l-3 by omega]
    omega
  have a := small (l-1)
  have b := small (l-2)
  have c := small (l-3)
  have d := small (l-4)
  have ht := (hsingle (l+1) (by omega)).2
  have hrl' : r l = -1 := by omega
  have prev : r (l-1) ≤ -8 := by omega
  have hs := (htwo l (l+1) (by omega) (by omega) (by omega)).2
  have front := hlin l
  have hl3 : 3 ≤ l := by
    by_cases h1 : l = 1
    · have h := hlast h1
      rw [← h1] at h
      omega
    by_cases h2 : l = 2
    · have he := hsecond h2
      rw [show l-1 = 1 by omega, show l-2 = 0 by omega, hr0,
        hneg (l-3) (by omega), hneg (l-4) (by omega)] at front
      rw [h2] at hrl' front
      have hu := (hsingle 2 (by decide)).2
      omega
    omega
  have b' := b.2.2 (by omega)
  have prev' : r (l-1) ≤ -9 := by omega
  -- Two earlier negative coefficients jointly constrain the last pair.
  have e := small (l-5)
  have f := small (l-6)
  have low := (htwo (l-2) (l-1) (by omega) (by omega) (by omega)).1
  rw [hlin (l-2), hlin (l-1),
    show l-2-1 = l-3 by omega, show l-2-2 = l-4 by omega,
    show l-2-3 = l-5 by omega, show l-2-4 = l-6 by omega,
    show l-1-1 = l-2 by omega, show l-1-2 = l-3 by omega,
    show l-1-3 = l-4 by omega, show l-1-4 = l-5 by omega] at low
  have bmin : -12 ≤ r (l-2) := by omega
  have beq : r (l-2) = -12 := by omega
  have cmax : r (l-3) ≤ -13 := by omega
  omega

#print axioms impossible

end FourDouble
