import CandidateGroupTests
import OrderArithmetic
import Mathlib.Algebra.BigOperators.Associated

/-!
# Missing primes and a common divisor of the orders

The natural representative of a unit permits use of the arithmetic
lemmas of PowerTests. All order conclusions here concern elements of
the quotient itself. The same finite product works for every base in U.
-/

namespace Zhou.Candidates

open Zhou.Orders

variable {p q ℓ : ℕ} [Fact q.Prime]

/-- A unit and its least nonnegative representative give the same
power tests, with either the field or ordinary integer arithmetic. -/
theorem unit_test (u : (ZMod q)ˣ) (n : ℕ) :
    u ^ n = 1 ↔ (u : ZMod q).val ^ n % q = 1 := by
  rw [← cast_one, Nat.cast_pow, ZMod.natCast_zmod_val, Units.ext_iff,
    Units.val_pow_eq_pow_val, Units.val_one]

/-- The order used by PowerTests is the actual order in G_q. -/
theorem projected_order (p : ℕ) (u : (ZMod q)ˣ) :
    PowerTests.IsOrder ((u : ZMod q).val ^ (2*p)) q (orderOf (u : G p q)) := by
  have he (n : ℕ) :
      (u : G p q)^n = 1 ↔ ((u : ZMod q).val ^ (2*p))^n % q = 1 := by
    rw [class_pow_eq_one, ← pow_mul, ← pow_mul, unit_test]
  exact ⟨orderOf_pos _, (he _).mp (pow_orderOf_eq_one _),
    fun n hn h => orderOf_le_of_pow_eq_one hn ((he n).mpr h)⟩

/-- No exponent at a prime away from 2p changes on projection. -/
theorem class_order_valuation (u : (ZMod q)ˣ) (hℓ : ¬ℓ ∣ 2*p) :
    (orderOf (u : G p q)).factorization ℓ = (orderOf u).factorization ℓ := by
  have hg : ¬ℓ ∣ (orderOf u).gcd (2*p) :=
    fun hd => hℓ (hd.trans (Nat.gcd_dvd_right _ _))
  rw [class_order_gcd, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply, Nat.factorization_eq_zero_of_not_dvd hg, Nat.sub_zero]

theorem missing_prime (u : (ZMod q)ˣ) (hℓ : ℓ.Prime) (hdiv : ℓ ∣ q-1)
    (hp : ¬ℓ ∣ 2*p) (hmiss : ¬ℓ ∣ orderOf (u : G p q)) :
    u^((q-1)/ℓ) = 1 := by
  have hu : ¬q ∣ (u : ZMod q).val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact u.ne_zero
  exact (unit_test u _).mpr (PowerTests.missingPrime
    ((prime_agrees q).mpr Fact.out) hu (projected_order p u)
    ((prime_agrees ℓ).mpr hℓ) hdiv hp hmiss)

/-- The common product in the order distribution theorem, once the
exceptional power residues have been removed. -/
theorem common_product (s : Finset ℕ) (U : Set (ZMod q)ˣ)
    (hs : ∀ ℓ ∈ s, ℓ.Prime ∧ ℓ ∣ q-1 ∧ ¬ℓ ∣ 2*p)
    (ht : ∀ ℓ ∈ s, ∀ u ∈ U, u^((q-1)/ℓ) ≠ 1) :
    ∀ u ∈ U, (∏ ℓ ∈ s, ℓ) ∣ orderOf (u : G p q) := by
  intro u hu
  apply Finset.prod_primes_dvd _ (fun ℓ h => (hs ℓ h).1.prime)
  intro ℓ h
  obtain ⟨hℓ, hdiv, hp⟩ := hs ℓ h
  exact of_not_not fun hmiss => ht ℓ h u hu (missing_prime u hℓ hdiv hp hmiss)

/-- Two as a unit at a candidate. Integer powers use inverses for
negative exponents. -/
def twoUnit (h8 : q % 8 = 1 ∨ q % 8 = 7) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime 2
    (Nat.coprime_two_left.mpr ((Fact.out : q.Prime).odd_of_ne_two (by omega)))

private theorem small_multiple {n : ℕ} {i : ℤ} (h : (n : ℤ) ∣ i)
    (hs : i.natAbs < n) : i = 0 := by
  have ha := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at ha
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt ha hs)

theorem signed_distinct {N : ℕ} {i j : ℤ} (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hs : 2*N < orderOf (twoUnit h8 : G p q))
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) (hne : i ≠ j) :
    ((twoUnit h8 ^ i : (ZMod q)ˣ) : G p q) ≠ ((twoUnit h8 ^ j : (ZMod q)ˣ) : G p q) := by
  intro h
  rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, ← orderOf_dvd_sub_iff_zpow_eq_zpow] at h
  exact hne (sub_eq_zero.mp (small_multiple h (by omega)))

theorem signed_hit_iff (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) (i : ℤ) :
    ((twoUnit h8 ^ i : (ZMod q)ˣ) : G p q) = target p h8 ↔
      (twoUnit h8 ^ (2*i+1))^p = 1 := by
  have h2 : (twoUnit h8 : ZMod q) = 2 := by simp [twoUnit]
  rw [target_iff, show 2*i+1 = 1+i*2 by omega, zpow_add, zpow_one, zpow_mul,
    zpow_two, ← pow_two, Units.ext_iff, Units.val_one, Units.val_pow_eq_pow_val,
    Units.val_mul, Units.val_pow_eq_pow_val, h2]

theorem signed_avoid {N : ℕ} {i : ℤ} (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hs : 2*N+1 < orderOf (twoUnit h8 : G p q)) (hi : i.natAbs ≤ N) :
    (twoUnit h8 ^ (2*i+1))^p ≠ 1 ∧
    ((twoUnit h8 ^ i : (ZMod q)ˣ) : G p q) ≠ target p h8 := by
  have hn : (twoUnit h8 ^ (2*i+1))^p ≠ 1 := by
    intro h
    have hd : (orderOf (twoUnit h8 : G p q) : ℤ) ∣ 2*i+1 := by
      rw [orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow,
        QuotientGroup.eq_one_iff, MonoidHom.mem_ker, powMonoidHom_apply,
        Nat.mul_comm 2 p, pow_mul, h, one_pow]
    have he := small_multiple hd (by omega)
    omega
  exact ⟨hn, (signed_hit_iff p h8 i).not.mpr hn⟩

#print axioms signed_distinct
#print axioms signed_hit_iff
#print axioms signed_avoid
#print axioms unit_test
#print axioms projected_order
#print axioms class_order_valuation
#print axioms missing_prime
#print axioms common_product

end Zhou.Candidates
