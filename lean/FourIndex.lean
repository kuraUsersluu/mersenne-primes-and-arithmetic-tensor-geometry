import Std

/-!
# Coefficient bounds for orders five, six and seven

Let T = (32-X)(64-X)(128-X). We use the coefficients of T*r in
degrees one and two together, and then proceed one degree at a time.
For a second polynomial a, a pair of adjacent coefficients of T*a
controls the sign of the coefficient following a negative one.
-/

namespace FourIndex

theorem upper (r f : Int → Int) (d : Int) (hd : 3 ≤ d)
    (h0 : 0 < r 0 ∧ r 0 ≤ 414)
    (hr : ∀ j, -460 ≤ r j ∧ r j ≤ 460)
    (hn : ∀ j, j < 0 → r j = 0)
    (hf : ∀ j, 0 < j → f j ≤ (if j = d then 360753 else 14753))
    (hlin : ∀ j, 0 < j → 262144 * r j - 14336 * r (j-1) +
      224 * r (j-2) - r (j-3) ≤ f j) :
    ∀ j : Int, 2 ≤ j → r j ≤ (if j = d then 1 else 0) := by
  have h2 : r 2 ≤ 0 := by
    have ht1 := hlin 1 (by decide)
    have ht2 := hlin 2 (by decide)
    rw [show (1:Int)-1 = 0 by decide, hn (1-2) (by decide), hn (1-3) (by decide)] at ht1
    rw [show (2:Int)-1 = 1 by decide, show (2:Int)-2 = 0 by decide,
      hn (2-3) (by decide)] at ht2
    have hf1 := hf 1 (by decide)
    have hf2 := hf 2 (by decide)
    rw [if_neg (show 1 ≠ d by omega)] at hf1
    rw [if_neg (show 2 ≠ d by omega)] at hf2
    -- Seven times the first inequality plus 128 times the second
    -- eliminates r 1, since 7*262144 = 128*14336.
    have bound : 128*262144*r 2 ≤ 135*14753 + 128*560*414 := by omega
    omega
  have aux (n : Nat) (j : Int) (hu : j ≤ n) (hl : 2 ≤ j) :
      r j ≤ (if j = d then 1 else 0) := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      by_cases eq : j = 2
      · rw [eq, if_neg (show 2 ≠ d by omega)]
        exact h2
      have hprev := ih (j-1) (by omega) (by omega)
      have h1 : r (j-1) ≤ 1 := by split at hprev <;> omega
      have h2' := hr (j-2)
      have h3 := hr (j-3)
      have ht := hlin j (by omega)
      have hmax := hf j (by omega)
      have bound : 262144*r j ≤ f j + 14336 + 225*460 := by omega
      split at hmax <;> split <;> omega
  exact fun j hj => aux j.toNat j (by omega) hj

/-- A negative coefficient in a positive degree below m-1 is followed
by another negative coefficient. -/
theorem follow (a b : Int → Int) (m : Int)
    (ha : ∀ j, -460 ≤ a j ∧ a j ≤ 460)
    (hlin : ∀ j, b j = 262144 * a j - 14336 * a (j-1) +
      224 * a (j-2) - a (j-3))
    (hb : ∀ j, 0 < j → j < m → b j ≤ 2625) :
    ∀ j : Int, 1 ≤ j → j+1 < m → a j < 0 → a (j+1) < 0 := by
  intro j hj hu hn
  have ht : b j + 64*b (j+1) =
      16777216*a (j+1) - 655360*a j + 160*a (j-2) - a (j-3) := by
    rw [hlin, hlin, show j+1-1 = j by omega, show j+1-2 = j-1 by omega,
      show j+1-3 = j-2 by omega]
    omega
  have hb0 := hb j (by omega) (by omega)
  have hb1 := hb (j+1) (by omega) hu
  have ha2 := ha (j-2)
  have ha3 := ha (j-3)
  omega

#print axioms upper
#print axioms follow

end FourIndex
