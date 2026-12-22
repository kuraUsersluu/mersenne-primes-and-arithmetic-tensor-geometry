import DiagonalCRTTable
import PowerTests

/-!
# Twelfth powers at the selected primes

Only three conditions defining the primes in Q₀ enter the local proof.
The interval for k is used to count the primes in the paper.
-/

namespace Zhou.DiagonalCRT

open Finset

/-- The congruences defining Q₀, without a size restriction on k. -/
def PowerCondition (G : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ q ∈ G, ∃ k : ℕ, q = k * p q + 1 ∧ 24 ∣ k ∧ 2^((q-1)/24) % q ≠ 1

variable {ι : Type*} {C G : Finset ℕ} {p : ℕ → ℕ} {a b : ι → ℕ}

theorem PowerCondition.mod_eight (hQ : PowerCondition G p) :
    ∀ q ∈ G, q % 8 = 1 := by
  intro q hq
  obtain ⟨k, he, hk, _⟩ := hQ q hq
  have h : 8 ∣ k * p q := dvd_mul_of_dvd_left (dvd_trans (by decide : 8 ∣ 24) hk) _
  omega

/-- Apply the rational power test at n = 24 to the actual numerator
a i * b j and denominator a h * b h before taking twelfth powers. -/
theorem twelfth_misses (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2) (hG : G ⊆ C)
    (hQ : PowerCondition G p) (hu : ∀ q ∈ C, ∀ i, ¬q ∣ a i ∧ ¬q ∣ b i) :
    ∀ q ∈ G, ∀ i j h, Y p (fun t => a t ^ 12) (fun t => b t ^ 12) 1 q i j h = 0 := by
  intro q hq i j h
  obtain ⟨k, he, hk, hfail⟩ := hQ q hq
  have prime := (hp q (hG hq)).1
  have ha : ¬q ∣ a i * b j := prime.not_dvd_mul (hu q (hG hq) i).1 (hu q (hG hq) j).2
  have hb : ¬q ∣ a h * b h := prime.not_dvd_mul (hu q (hG hq) h).1 (hu q (hG hq) h).2
  have hq' : PrimeArithmetic.Prime q := Nat.prime_def.mp prime
  rw [Y, if_neg]
  intro hit
  rw [one_mul, ← mul_pow, ← mul_pow, ← pow_mul (a i * b j) 12 2,
    ← pow_mul (a h * b h) 12 2] at hit
  exact hfail (PowerTests.rationalPowerTest hq' he hk ha hb hit)

/-- For twelfth powers the zero-class test has exponent 24p
on the products before taking powers. -/
theorem twelfth_separated :
    Separated G p (fun i => a i ^ 12) (fun i => b i ^ 12) ↔
      ∀ q ∈ G, ∀ i j h, (a i * b j)^(24*p q) % q = (a h * b h)^(24*p q) % q →
        i = j ∧ j = h := by
  unfold Separated
  simp only [← mul_pow, ← pow_mul, ← Nat.mul_assoc, show 12*2 = 24 by decide]

#print axioms PowerCondition.mod_eight
#print axioms twelfth_misses
#print axioms twelfth_separated

end Zhou.DiagonalCRT
