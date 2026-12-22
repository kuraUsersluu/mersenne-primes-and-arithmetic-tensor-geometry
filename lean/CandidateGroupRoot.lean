import CandidateGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring

/-!
# A square root in the unit group of a candidate prime

If z⁴ = -1 in an algebraic closure, then (z - z³)² = 2. For
q congruent to 1 or 7 modulo eight, Frobenius fixes z - z³.
This gives the square test without choosing a generator.
-/

namespace Zhou.Candidates

variable {q : ℕ} [Fact q.Prime]

private theorem square_test (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (h2 : (2 : ZMod q) ≠ 0) : (2 : ZMod q)^((q-1)/2) = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : (AlgebraicClosure (ZMod q))) (by decide : 0 < (4 : ℕ))
  have hz8 : z^8 = 1 := by
    calc
      z^8 = (z^4)^2 := pow_mul z 4 2
      _ = 1 := by rw [hz]; simp
  have hs : (z - z^3)^2 = 2 := by
    calc
      _ = z^2 - 2*z^4 + z^2*z^4 := by ring
      _ = 2 := by rw [hz]; ring
  have hf : (z - z^3)^q = z - z^3 := by
    rw [sub_pow_char, ← pow_mul]
    rcases h8 with h | h
    · rw [pow_eq_pow_of_modEq (show q ≡ 1 [MOD 8] from h) hz8, pow_one,
        pow_eq_pow_of_modEq (show 3*q ≡ 3 [MOD 8] from by
          change (3*q) % 8 = 3
          omega) hz8]
    · rw [pow_eq_pow_of_modEq (show q ≡ 7 [MOD 8] from h) hz8,
        pow_eq_pow_of_modEq (show 3*q ≡ 5 [MOD 8] from by
          change (3*q) % 8 = 5
          omega) hz8]
      calc
        z^7 - z^5 = z^4*z^3 - z^4*z := by ring
        _ = _ := by rw [hz]; ring
  have hm := (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).injective
  have hn : (2 : (AlgebraicClosure (ZMod q))) ≠ 0 := by
    intro h
    exact h2 (hm (by simpa only [map_ofNat, map_zero] using h))
  have hw : z - z^3 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    exact hn hs.symm
  have he : 2 ∣ q-1 := by omega
  apply hm
  rw [map_pow, map_ofNat, map_one, ← hs, ← pow_mul, Nat.mul_div_cancel' he]
  apply mul_right_cancel₀ hw
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : q.Prime).one_lt.le, hf]

/-- The candidate congruence supplies a square root among the units. -/
theorem unit_square (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    ∃ α : (ZMod q)ˣ, (α : ZMod q)^2 = 2 := by
  have hc := Nat.coprime_two_left.mpr ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  have h2 : (2 : ZMod q) ≠ 0 := by
    simpa using ((ZMod.isUnit_iff_coprime 2 q).mpr hc).ne_zero
  have he : 2 ∣ Nat.card (ZMod q)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  have h : (ZMod.unitOfCoprime 2 hc) ^ (Nat.card (ZMod q)ˣ / 2) = 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units, Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_one, ZMod.coe_unitOfCoprime, Nat.cast_two]
    exact square_test h8 h2
  obtain ⟨α, ha⟩ := (power_iff he _).mpr h
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_two] at ha
  exact ⟨α, ha⟩

#print axioms unit_square

end Zhou.Candidates
