import OrderComparison
import PowerTests
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime divisors of Mersenne numbers and order valuations

Here d is the least positive exponent giving 1, as in PowerTests.
The last theorem bounds the actual weighted test error by counts with
the larger-prime restriction still in place. The two arithmetic
conditions on the right are those of the last proposition of the paper.
-/
namespace Zhou.Orders
open Finset PowerTests

theorem prime_agrees (q : ℕ) : PrimeArithmetic.Prime q ↔ Nat.Prime q := by
  rw [Nat.prime_def]
  rfl

variable {a d q p ℓ j : ℕ}

theorem order_dvd (hq : q.Prime) (ha : ¬q ∣ a) (hd : IsOrder a q d) :
    d ∣ q - 1 := (hd.pow_iff hq.one_lt _).mp
      (PrimeArithmetic.fermat ((prime_agrees q).mpr hq) ha)

/-- The prime order is forced by the prime exponent, rather than
just being a divisor of it. -/
theorem prime_order_iff (hq : 2 < q) (hp : p.Prime) (hd : IsOrder 2 q d) :
    q ∣ 2 ^ p - 1 ↔ d = p := by
  have hq' : 1 < q := by omega
  rw [mersenne_iff hq', hd.pow_iff hq']
  constructor
  · intro h
    rcases hp.eq_one_or_self_of_dvd d h with h1 | h2
    · have hb := hd.period
      rw [h1, pow_one, Nat.mod_eq_of_lt hq] at hb
      contradiction
    · exact h2
  · rintro rfl
    exact dvd_refl _

/-- The literal vector of prime exponents. It is zero at nonprimes. -/
def valuations (n : ℕ) : Vector := fun ℓ => n.factorization ℓ

theorem order_le (hq : q.Prime) (ha : ¬q ∣ a) (hd : IsOrder a q d) :
    valuations d ≤ valuations (q - 1) := by
  have hn := Nat.sub_pos_of_lt hq.one_lt
  exact (Nat.factorization_le_iff_dvd hd.positive.ne' hn.ne').mpr
    (order_dvd hq ha hd)

/-- At fixed valuation k of q-1, the order exponent is at most k-j
precisely when the index is divisible by ℓ^j. -/
theorem local_index (hq : q.Prime) (ha : ¬q ∣ a) (hd : IsOrder a q d)
    (hl : ℓ.Prime) {k : ℕ} (hk : valuations (q-1) ℓ = k) (hj : j ≤ k) :
    valuations d ℓ ≤ k-j ↔ ℓ ^ j ∣ (q-1)/d := by
  have hn := Nat.sub_pos_of_lt hq.one_lt
  have hr := order_dvd hq ha hd
  have hi : 0 < (q-1) / d := Nat.div_pos (Nat.le_of_dvd hn hr) hd.positive
  rw [hl.pow_dvd_iff_le_factorization hi.ne']
  have he : valuations d ℓ + ((q-1)/d).factorization ℓ = k := by
    unfold valuations at hk ⊢
    rw [← hk, ← Nat.mul_div_cancel' hr, Nat.factorization_mul hd.positive.ne' hi.ne']
    simp [Nat.mul_div_cancel' hr]
  omega

/-- Every exceptional prime is detected by one of the two concrete
arithmetic tests. The second test may also succeed when ℓ divides d. -/
theorem exceptional_test (hq : q.Prime) (ha : ¬q ∣ a) (hd : IsOrder a q d)
    (hl : ℓ.Prime) (hb : exceptional (valuations (q-1)) (valuations d) ℓ) :
    ℓ ^ 2 ∣ q-1 ∨ (ℓ ∣ q-1 ∧ a ^ ((q-1)/ℓ) % q = 1) := by
  have hn := Nat.sub_pos_of_lt hq.one_lt
  rcases hb with hsq | ⟨hpos,hzero⟩
  · exact Or.inl ((hl.pow_dvd_iff_le_factorization hn.ne').mpr hsq)
  have hlq := (hl.dvd_iff_one_le_factorization hn.ne').mpr hpos
  have hlcop : ℓ.Coprime d := by
    rw [hl.coprime_iff_not_dvd, hl.dvd_iff_one_le_factorization hd.positive.ne']
    unfold valuations at hzero
    omega
  exact Or.inr ⟨hlq, (hd.pow_iff hq.one_lt _).mpr
    ((Nat.dvd_div_iff_mul_dvd hlq).mpr
      (hlcop.mul_dvd_of_dvd_of_dvd hlq (order_dvd hq ha hd)))⟩

theorem prime_sample_bound (X I : Finset ℕ) (a : ℕ) (d : ℕ → ℕ)
    (hq : ∀ q ∈ X, q.Prime) (ha : ∀ q ∈ X, ¬q ∣ a)
    (hd : ∀ q ∈ X, IsOrder a q (d q)) (hi : ∀ i ∈ I, i.Prime)
    (w : ℕ → ℝ) (hw : ∀ q ∈ X, 0 ≤ w q)
    (D : Vector → Prop) (hD : Decreasing D)
    (F : ℕ → Vector → Vector → ℝ) (hf : ∀ q ∈ X, ∀ u v, |F q u v| ≤ 1)
    (hs : ∀ q ∈ X, ∀ u v, ¬D v → F q u v = 0) :
    |(∑ q ∈ X, w q * F q (valuations (q-1)) (valuations (d q))) -
      (∑ q ∈ X, w q * F q (replaceOn I (valuations (q-1)) (valuations (q-1)))
          (replaceOn I (valuations (q-1)) (valuations (d q))))| ≤
    2 * ∑ i ∈ I, mass X w (fun q =>
      (i ^ 2 ∣ q-1 ∨ (i ∣ q-1 ∧ a ^ ((q-1)/i) % q = 1)) ∧
      D (above I i (valuations (q-1)))) := by
  classical
  refine (largest_bound X w I D hD (fun q => valuations (q-1))
    (fun q => valuations (d q)) (fun q h => order_le (hq q h) (ha q h) (hd q h))
    hw F hf hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i hii
  unfold mass
  apply sum_le_sum
  intro q hqq
  simp only [onEvent]
  split
  · next h =>
      have hh := exceptional_test (hq q hqq) (ha q hqq) (hd q hqq) (hi i hii) h.1
      rw [if_pos ⟨hh,h.2⟩]
  · split
    · exact hw q hqq
    · exact le_rfl

#print axioms prime_agrees
#print axioms order_dvd
#print axioms prime_order_iff
#print axioms order_le
#print axioms local_index
#print axioms exceptional_test
#print axioms prime_sample_bound
end Zhou.Orders
