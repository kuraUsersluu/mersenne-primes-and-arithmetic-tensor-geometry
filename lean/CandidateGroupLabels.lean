import CandidateGroupPowers
import CandidateGroupFractions

/-!
# From powers of classes to fractions and bounded integer witnesses

Every unit has a positive integer representative less than q. Consequently
the power test for c_*(q) is equivalent both to a hit by the d-th power of
a fraction and to one by the d-th power of a single such integer.
-/

namespace Zhou.Candidates

variable {p q k a b d : ℕ} [Fact q.Prime]

theorem unit_representative (u : (ZMod q)ˣ) :
    ∃ a : ℕ, 0 < a ∧ a < q ∧ ∃ h : a.Coprime q, ZMod.unitOfCoprime a h = u := by
  have hc : (u : ZMod q).val.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  refine ⟨(u : ZMod q).val, Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero),
    ZMod.val_lt _, hc, ?_⟩
  exact Units.ext (by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])

theorem class_representative (c : G p q) :
    ∃ a : ℕ, 0 < a ∧ a < q ∧ ∃ h : a.Coprime q, (ZMod.unitOfCoprime a h : G p q) = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (powMonoidHom (2*p) : (ZMod q)ˣ →* (ZMod q)ˣ).ker c
  obtain ⟨a, ha, hlt, hu, rfl⟩ := unit_representative u
  exact ⟨a, ha, hlt, hu, rfl⟩

private theorem unit_pow (ha : a.Coprime q) (d : ℕ) :
    ZMod.unitOfCoprime (a^d) (ha.pow_left d) = (ZMod.unitOfCoprime a ha)^d := by
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_pow]

/-- The d-th power of a fraction hits the target precisely under
the congruence used by the integer tests. -/
theorem fraction_power_iff (p d : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (ha : a.Coprime q) (hb : b.Coprime q) :
    ((ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime b hb : (ZMod q)ˣ) : G p q)^d =
        target p h8 ↔ (2 * a^(2*d))^p % q = (b^(2*d))^p % q := by
  have h := target_fraction_iff (p := p) h8 (ha.pow_left d) (hb.pow_left d)
  rw [unit_pow, unit_pow, ← div_pow, QuotientGroup.mk_pow, ← pow_mul, ← pow_mul b d,
    Nat.mul_comm d 2] at h
  exact h

/-- A successful power test has a witness in the interval 1 through q-1. -/
theorem integer_power_iff (hpair : q = k*p+1) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hd : 2*d ∣ k) :
    2^((q-1)/(2*d)) % q = 1 ↔
      ∃ a : ℕ, 0 < a ∧ a < q ∧ (2 * a^(2*d))^p % q = 1 := by
  have h₁ : ZMod.unitOfCoprime 1 (Nat.coprime_one_left q) = 1 :=
    Units.ext (by simp)
  have hit (a : ℕ) (ha : a.Coprime q) :
      (ZMod.unitOfCoprime a ha : G p q)^d = target p h8 ↔ (2 * a^(2*d))^p % q = 1 := by
    simpa only [h₁, div_one, one_pow, Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt] using
      fraction_power_iff p d h8 ha (Nat.coprime_one_left q)
  rw [← target_power_iff hpair h8 hd]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha, hlt, hu, rfl⟩ := class_representative c
    exact ⟨a, ha, hlt, (hit a hu).mp hc⟩
  · rintro ⟨a, ha, hlt, hh⟩
    have hu := ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr
      (fun he => hlt.not_ge (Nat.le_of_dvd ha he))).symm
    exact ⟨_, (hit a hu).mpr hh⟩

/-- The conclusion of PowerTests.rationalCriterion, now with no generator
or root supplied as an input. -/
theorem rational_power_iff (hpair : q = k*p+1) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hd : 2*d ∣ k) :
    2^((q-1)/(2*d)) % q = 1 ↔
      ∃ a b : ℕ, ¬q ∣ a ∧ ¬q ∣ b ∧ (2 * a^(2*d))^p % q = (b^(2*d))^p % q := by
  have hq := (Fact.out : q.Prime)
  constructor
  · intro h
    obtain ⟨a, ha, hlt, hh⟩ := (integer_power_iff hpair h8 hd).mp h
    exact ⟨a, 1, fun he => hlt.not_ge (Nat.le_of_dvd ha he),
      fun he => hq.one_lt.not_ge (Nat.le_of_dvd (by decide) he),
      by rw [one_pow, one_pow, Nat.mod_eq_of_lt hq.one_lt, hh]⟩
  · rintro ⟨a, b, ha, hb, hh⟩
    exact (target_power_iff hpair h8 hd).mp ⟨_, (fraction_power_iff p d h8
      (hq.coprime_iff_not_dvd.mpr ha).symm (hq.coprime_iff_not_dvd.mpr hb).symm).mpr hh⟩

#print axioms unit_representative
#print axioms class_representative
#print axioms fraction_power_iff
#print axioms integer_power_iff
#print axioms rational_power_iff

end Zhou.Candidates
