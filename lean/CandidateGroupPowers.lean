import CandidateGroupTests

/-!
# The power test for the target class

The criterion applies for every divisor 2d of k. In particular it tests
membership in 12G_q using the ordinary exponent (q - 1)/24. No generator
of the group or choice of a square root is part of the hypotheses.
-/

namespace Zhou.Candidates

variable {p q k d : ℕ} [Fact q.Prime]

theorem target_pow_eq_one (p n : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    (target p h8)^n = 1 ↔ 2^(p*n) % q = 1 := by
  rw [target, inv_pow, inv_eq_one, class_pow_eq_one, Units.ext_iff,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one,
    pow_mul _ 2 p, (unit_square h8).choose_spec, ← pow_mul,
    ← cast_one, Nat.cast_pow, Nat.cast_two]

/-- This equivalence has the actual quotient on the left and the natural
number congruence on the right. -/
theorem target_power_iff (hpair : q = k*p+1) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hd : 2*d ∣ k) :
    (∃ y : G p q, y^d = target p h8) ↔ 2^((q-1)/(2*d)) % q = 1 := by
  obtain ⟨m, hm⟩ := hd
  have he : q-1 = 2*p*(d*m) := by
    rw [hpair, Nat.add_sub_cancel, hm]
    ac_rfl
  have he' : q-1 = 2*d*(p*m) := by rw [he]; ac_rfl
  have hq := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  have hp : 2*p ∣ q-1 := ⟨_, he⟩
  have hd' : 2*d ∣ q-1 := ⟨_, he'⟩
  have hcard : Nat.card (G p q) = d*m := by
    rw [group_card hp, he, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hp hq)]
  have hdc : d ∣ Nat.card (G p q) := ⟨_, hcard⟩
  rw [power_iff hdc, hcard, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hdc Nat.card_pos),
    target_pow_eq_one, he', Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hd' hq)]

omit [Fact q.Prime] in
/-- The hypothesis 24 ∣ k already forces the candidate congruence. -/
theorem anchor_residue (hpair : q = k*p+1) (hk : 24 ∣ k) :
    q % 8 = 1 ∨ q % 8 = 7 := by
  have hd := dvd_trans (by decide : 8 ∣ 24) (dvd_trans hk (Nat.dvd_mul_right k p))
  left
  rw [hpair]
  omega

theorem anchor_iff (hpair : q = k*p+1) (hk : 24 ∣ k) :
    (∃ y : G p q, y^12 = target p (anchor_residue hpair hk)) ↔
      2^((q-1)/24) % q = 1 :=
  target_power_iff hpair (anchor_residue hpair hk) hk

/-- A failed power test rules out the identity class, hence divisibility. -/
theorem failed_power (hpair : q = k*p+1) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hd : 2*d ∣ k) (hfail : 2^((q-1)/(2*d)) % q ≠ 1) :
    (¬∃ y : G p q, y^d = target p h8) ∧ target p h8 ≠ 1 ∧ ¬q ∣ 2^p-1 := by
  have h := (target_power_iff hpair h8 hd).not.mpr hfail
  have hn : target p h8 ≠ 1 := fun he => h ⟨1, (one_pow d).trans he.symm⟩
  exact ⟨h, hn, (target_divisor_iff p h8).not.mp hn⟩

#print axioms target_pow_eq_one
#print axioms target_power_iff
#print axioms anchor_residue
#print axioms anchor_iff
#print axioms failed_power

end Zhou.Candidates
