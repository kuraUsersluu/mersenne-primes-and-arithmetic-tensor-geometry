import OrderArithmetic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Prime divisors and the candidate conditions

The introduction of *Small prime factors of the multipliers in prime pairs*
uses an even multiplier and one of two residue classes modulo eight.
Every divisor of the multiplier gives a necessary power test.
The converse below uses the multiplier itself as one of the divisors.
-/

namespace Zhou.Candidates

open Zhou.Orders PowerTests

variable {p q r : ℕ}

/-- A natural representative of a square root can be used in
`PowerTests.targetCriterion`. The condition here is exactly the
restriction on the candidate prime modulo eight. -/
theorem square_iff (hq : q.Prime) (hodd : q ≠ 2) :
    (∃ α : ℕ, α^2 % q = 2 % q) ↔ q % 8 = 1 ∨ q % 8 = 7 := by
  letI : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.exists_sq_eq_two_iff hodd]
  constructor
  · rintro ⟨α, h⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_two, pow_two] at h
    exact ⟨(α : ZMod q), h.symm⟩
  · rintro ⟨α, h⟩
    refine ⟨α.val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val,
      Nat.cast_two, pow_two]
    exact h.symm

/-- The square root supplied by an odd exponent only needs divisibility,
even when the Mersenne number itself is composite. -/
theorem divisor_square (hp : p % 2 = 1) (hq : 1 < q) (h : q ∣ 2^p - 1) :
    (2 ^ ((p+1)/2)) ^ 2 % q = 2 % q := by
  rw [← Nat.pow_mul, show (p+1)/2*2 = p+1 by omega, Nat.pow_succ,
    Nat.mul_mod, (mersenne_iff hq).mp h, Nat.one_mul, Nat.mod_mod]

/-- For odd prime p, every prime divisor has the required multiplier,
satisfies the restriction modulo eight and passes every available test. -/
theorem divisor_iff (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) :
    q ∣ 2^p - 1 ↔ ∃ k : ℕ, 0 < k ∧ 2 ∣ k ∧ q = k*p+1 ∧
      (q % 8 = 1 ∨ q % 8 = 7) ∧ ∀ n : ℕ, n ∣ k → 2^((q-1)/n) % q = 1 := by
  constructor
  · intro h
    have hp' := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    have ha : ¬q ∣ 2 := by
      intro hd
      have hz : 2^p % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hd hp.pos.ne')
      rw [(mersenne_iff hq.one_lt).mp h] at hz
      contradiction
    have hq2 : 2 < q := by
      have hne : q ≠ 2 := fun e => ha (e ▸ dvd_refl _)
      have := hq.one_lt
      omega
    obtain ⟨d, hd⟩ := existsOrder ((prime_agrees q).mpr hq) ha
    have he := (prime_order_iff hq2 hp hd).mp h
    subst d
    obtain ⟨k, hk⟩ := order_dvd hq ha hd
    rw [Nat.mul_comm] at hk
    have hpair : q = k*p+1 := by omega
    have hk0 : 0 < k := by
      by_contra! hz
      rw [show k = 0 by omega, Nat.zero_mul] at hpair
      omega
    have h8 := (square_iff hq hq2.ne').mp ⟨_, divisor_square hp' hq.one_lt h⟩
    have hk2 : 2 ∣ k := by
      have heven : (q-1) % 2 = 0 := by omega
      rw [hk, Nat.mul_mod, hp', Nat.mul_one, Nat.mod_mod] at heven
      exact Nat.dvd_of_mod_eq_zero heven
    exact ⟨k, hk0, hk2, hpair, h8, fun _ hn => powerTest hq.one_lt hpair hn h⟩
  · rintro ⟨k, hk, _, hpair, _, tests⟩
    have ht := tests k (dvd_refl k)
    rw [hpair, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hk, ← hpair] at ht
    exact (mersenne_iff hq.one_lt).mpr ht

/-- In the candidate window the exponent is the only prime divisor
of q-1 greater than the square root of q. -/
theorem unique_exponent (hq : 1 < q) (hp : p.Prime) (hr : r.Prime)
    (hpd : p ∣ q-1) (hrd : r ∣ q-1) (hpq : q < p^2) (hrq : q < r^2) :
    p = r := by
  by_contra h
  have hc : p.Coprime r := (Nat.coprime_primes hp hr).mpr h
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq)
    (hc.mul_dvd_of_dvd_of_dvd hpd hrd)
  have hlt : q < p*r := by
    rcases le_total p r with hpr | hrp
    · rw [pow_two] at hpq
      exact hpq.trans_le (Nat.mul_le_mul_left _ hpr)
    · rw [pow_two] at hrq
      exact hrq.trans_le (Nat.mul_le_mul_right _ hrp)
  omega

#print axioms square_iff
#print axioms divisor_square
#print axioms divisor_iff
#print axioms unique_exponent

end Zhou.Candidates
