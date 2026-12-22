import PrecisionDecision
import MixedMoments

/-!
# The 96-bit test

Only the number of ones is bounded. The supplied residues need not have
been computed on a smaller multiset. Orders one and three cost zero bits.
-/

namespace ReducedMoments
open PowerMoments

def digits (i : Nat) : Nat := [0,0,10,0,18,21,23,24].getD i 0

theorem precision : PowerSamples.enough 7 digits 24 ∧ TotalPrecision.bits digits = 96 :=
  (TotalPrecision.equality24 _).mpr rfl

def supplied (C D : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 7 → C i % 2^digits i = D i % 2^digits i

def test (C : Nat → Nat) : Prop :=
  (15*C 7 + 3720*C 5 + 16384*C 2) % 2^24 = (302715 + 434*C 6 + 9920*C 4) % 2^24

private theorem plus {a b c d : Nat} (h : a % 2^24 = b % 2^24)
    (h' : c % 2^24 = d % 2^24) : (a+c) % 2^24 = (b+d) % 2^24 := by
  rw [Nat.add_mod, h, h', ← Nat.add_mod]

private theorem large {r i c d : Nat} (hc : 2^d ∣ c) (h : 24 ≤ d + r*i) :
    c * (2^r)^i % 2^24 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.dvd_trans (Nat.pow_dvd_pow 2 h)
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_dvd_mul_right hc _

private theorem entry_large (r : Nat) (hr : 5 ≤ r) :
    (15*(2^r)^7 + 3720*(2^r)^5 + 16384*(2^r)^2) % 2^24 =
    (0 + 434*(2^r)^6 + 9920*(2^r)^4) % 2^24 := by
  have multiple (i d : Nat) (ht : 24 ≤ d + 5*i) : 24 ≤ d + r*i :=
    Nat.le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_right i hr) d)
  have h7 := large (r:=r) (i:=7) (c:=15) (d:=0) (by decide) (multiple _ _ (by decide))
  have h5 := large (r:=r) (i:=5) (c:=3720) (d:=3) (by decide) (multiple _ _ (by decide))
  have h2 := large (r:=r) (i:=2) (c:=16384) (d:=14) (by decide) (multiple _ _ (by decide))
  have h6 := large (r:=r) (i:=6) (c:=434) (d:=1) (by decide) (multiple _ _ (by decide))
  have h4 := large (r:=r) (i:=4) (c:=9920) (d:=6) (by decide) (multiple _ _ (by decide))
  have e : (0:Nat) % 2^24 = 0 := by decide
  exact plus (plus (h7.trans e.symm) (h5.trans h6.symm)) (h2.trans h4.symm)

private theorem entry (r : Nat) :
    (15*(2^r)^7 + 3720*(2^r)^5 + 16384*(2^r)^2) % 2^24 =
    ((if r=0 then 9765 else 0) + 434*(2^r)^6 + 9920*(2^r)^4) % 2^24 := by
  by_cases h : r < 5
  · have small : ∀ j : Fin 5,
        (15*(2^j.val)^7 + 3720*(2^j.val)^5 + 16384*(2^j.val)^2) % 2^24 =
        ((if j.val=0 then 9765 else 0) + 434*(2^j.val)^6 + 9920*(2^j.val)^4) % 2^24 := by
      decide +kernel
    exact small ⟨r,h⟩
  rw [if_neg (by omega : r ≠ 0)]
  exact entry_large r (by omega)

private theorem term (r b : Nat) :
    (15*(b*(2^r)^7) + 3720*(b*(2^r)^5) + 16384*(b*(2^r)^2)) % 2^24 =
    (9765*(if r=0 then b else 0) + 434*(b*(2^r)^6) + 9920*(b*(2^r)^4)) % 2^24 := by
  have eq : b*(15*(2^r)^7 + 3720*(2^r)^5 + 16384*(2^r)^2) % 2^24 =
      b*((if r=0 then 9765 else 0) + 434*(2^r)^6 + 9920*(2^r)^4) % 2^24 := by
    rw [Nat.mul_mod, entry, ← Nat.mul_mod]
  have he : b*(if r=0 then 9765 else 0) = 9765*(if r=0 then b else 0) := by
    split <;> simp [Nat.mul_comm]
  simp only [Nat.mul_add, he, Nat.mul_left_comm b 15, Nat.mul_left_comm b 3720,
    Nat.mul_left_comm b 16384, Nat.mul_left_comm b 434, Nat.mul_left_comm b 9920] at eq
  exact eq

theorem congruence (xs : List (Nat × Nat)) :
    (15*moment xs 7 + 3720*moment xs 5 + 16384*moment xs 2) % 2^24 =
    (9765*ones xs + 434*moment xs 6 + 9920*moment xs 4) % 2^24 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,b⟩
    simp only [moment, ones, Nat.mul_add]
    have h := plus (term r b) ih
    exact (congrArg (fun n : Nat => n % 2^24) (by ac_rfl : _ = _)).trans
      (h.trans (congrArg (fun n : Nat => n % 2^24) (by ac_rfl : _ = _)))

private theorem scale {x y c h : Nat} (he : x % 2^h = y % 2^h)
    (hh : h ≤ 24) (hc : 2^(24-h) ∣ c) : c*x % 2^24 = c*y % 2^24 := by
  have hm : 2^24 = 2^(24-h)*2^h := by rw [← Nat.pow_add, Nat.sub_add_cancel hh]
  obtain ⟨a,ha⟩ := hc
  have e : 2^(24-h)*x % 2^24 = 2^(24-h)*y % 2^24 := by
    rw [hm, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, he]
  rw [ha, Nat.mul_comm _ a, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod, e, ← Nat.mul_mod]

theorem supplied_iff {C D : Nat → Nat} (hs : supplied C D) : test C ↔ test D := by
  have h7 := scale (c:=15) (hs 7 (by decide) (by decide)) (by decide) (by decide)
  have h5 := scale (c:=3720) (hs 5 (by decide) (by decide)) (by decide) (by decide)
  have h2 := scale (c:=16384) (hs 2 (by decide) (by decide)) (by decide) (by decide)
  have h6 := scale (c:=434) (hs 6 (by decide) (by decide)) (by decide) (by decide)
  have h4 := scale (c:=9920) (hs 4 (by decide) (by decide)) (by decide) (by decide)
  unfold test
  rw [plus (plus h7 h5) h2, plus (plus (by rfl : 302715 % 2^24 = 302715 % 2^24) h6) h4]

private theorem cancel_add {x y a b : Nat}
    (h : (x+a+b) % 2^24 = (y+a+b) % 2^24) : x % 2^24 = y % 2^24 := by
  omega

/-- The strict upper bound applies to the number of ones. Both the count residue and the 96 digits are inputs. -/
theorem five (xs : List (Nat × Nat)) (hz : ones xs < 31 + 9*2^24)
    (C : Nat → Nat) (hs : supplied C (moment xs)) :
    ones xs = 31 ↔ ones xs % 36 = 31 ∧ test C := by
  rw [supplied_iff hs, test, congruence]
  constructor
  · intro h
    rw [h]
    exact ⟨by decide, rfl⟩
  · rintro ⟨h36,h⟩
    have hc := cancel_add h
    rw [Nat.mul_comm 9765, show 302715 = 31*9765 by decide] at hc
    exact PrecisionDecision.separate hz h36 (PrimeArithmetic.cancelMod (by decide : (2^24).Coprime 9765) hc)

open Dyadic ZhouProduct ProductCount

/-- Applying the criterion to the original interval, with a separate
upper bound on the count and no change in the set of exponents. -/
theorem fourth (hz : Zhou.count 4 < 31 + 9*2^24)
    (C : Nat → Nat) (hs : supplied C
      (moment (MersenneMoments.entries (MersenneMoments.candidates 4)))) :
    Zhou.count 4 = 31 ↔
      (38 * totalProduct G 16 16 ^ 2) % 135 = 2^(bits (totalProduct G 16 16)) % 135 ∧
      test C := by
  have hx : ones (MersenneMoments.entries (MersenneMoments.candidates 4)) < 31 + 9*2^24 :=
    by rw [MersenneMoments.on_candidates]; exact hz
  have h := five _ hx C hs
  rw [MersenneMoments.on_candidates, MixedMoments.fourth_mod] at h
  exact h

#print axioms precision
#print axioms congruence
#print axioms supplied_iff
#print axioms five
#print axioms fourth
end ReducedMoments
