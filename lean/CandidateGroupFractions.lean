import CandidateGroupTests

/-!
# Integer multipliers and fractional labels

The tests in the quotient are exactly the congruences with cleared
denominators when all three inputs give units.
-/

namespace Zhou.Candidates

variable {p q v a b : ℕ} [Fact q.Prime]

/-- The literal divisibility test Y_v(q) for a natural multiplier. -/
theorem shifted_divisor_iff (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hv : v.Coprime q) :
    shifted p h8 (ZMod.unitOfCoprime v hv) = 1 ↔ q ∣ (2*v^2)^p - 1 := by
  have hpos : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, Nat.coprime_zero_left] at hv
    exact (Fact.out : q.Prime).ne_one hv
  have hle : 1 ≤ (2*v^2)^p := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hpos))
  rw [shifted_one_iff, ZMod.coe_unitOfCoprime, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub hle, Nat.cast_one, sub_eq_zero, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_two, Nat.cast_pow]

/-- For t = a/b the integer test clears the denominator after reducing
v, a and b to units. The numerator and denominator need not be coprime
to each other. -/
theorem shifted_fraction_iff (h8 : q % 8 = 1 ∨ q % 8 = 7) (hv : v.Coprime q)
    (ha : a.Coprime q) (hb : b.Coprime q) :
    ((ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime b hb : (ZMod q)ˣ) : G p q) =
      shifted p h8 (ZMod.unitOfCoprime v hv) ↔
    (2 * (v * a)^2)^p % q = (b^2)^p % q := by
  have hn := ((ZMod.isUnit_iff_coprime b q).mpr hb).ne_zero
  rw [shifted_iff, Units.val_div_eq_div_val, ZMod.coe_unitOfCoprime,
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ← mul_div_assoc, div_pow,
    ← mul_div_assoc, div_pow, div_eq_iff (pow_ne_zero p (pow_ne_zero 2 hn)),
    one_mul, ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_two]

theorem target_fraction_iff (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (ha : a.Coprime q) (hb : b.Coprime q) :
    ((ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime b hb : (ZMod q)ˣ) : G p q) =
      target p h8 ↔
    (2 * a^2)^p % q = (b^2)^p % q := by
  have h1 : ZMod.unitOfCoprime 1 (Nat.coprime_one_left q) = 1 :=
    Units.ext (by simp)
  simpa only [h1, shifted, QuotientGroup.mk_one, div_one, one_mul] using
    shifted_fraction_iff (p := p) h8 (Nat.coprime_one_left q) ha hb

#print axioms shifted_divisor_iff
#print axioms shifted_fraction_iff
#print axioms target_fraction_iff

end Zhou.Candidates
