import MixedMoments
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A small certificate for the number of prime exponents

Five applications of a binomial coefficient inequality suffice for the
numerical hypothesis of both count tests for the block of index four.
There is no enumeration of the interval and no list of primes as input.
-/

namespace CandidateBound
open Finset

private theorem carry {p n k : ℕ} (hp : p.Prime)
    (hc : p ≤ n % p + k % p) : p ∣ (n+k).choose k := by
  rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne',
    Nat.factorization_choose' hp (show Nat.log p (n+k) < Nat.log p (n+k) + 2 by omega)]
  apply Finset.card_pos.mpr
  refine ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
  simpa [add_comm] using hc

def coeff (k : ℕ) := (6*k).choose (3*k) * (3*k).choose k

theorem prime_dvd {p k : ℕ} (hp : p.Prime) (hl : k < p) (hu : p ≤ 6*k) :
    p ∣ coeff k := by
  unfold coeff
  by_cases h : 3*k < p ∨ (p ≤ 2*k ∧ 3*k < 2*p)
  · apply dvd_mul_of_dvd_left
    rw [show 6*k = 3*k+3*k by omega]
    apply carry hp
    rcases h with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (show p ≤ 3*k by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · apply dvd_mul_of_dvd_right
    rw [show 3*k = 2*k+k by omega]
    apply carry hp
    rw [Nat.mod_eq_of_lt hl]
    by_cases he : 2*k < p
    · rw [Nat.mod_eq_of_lt he]
      omega
    · rw [Nat.mod_eq_sub_mod (show p ≤ 2*k by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem coeff_upper (k : ℕ) : coeff k ≤ 432^k := by
  have h : 2^(2*k) * (3*k).choose k ≤ 3^(3*k) := by
    have h1 := Finset.single_le_sum
      (f := fun i => (1:ℕ)^i * 2^(3*k-i) * (3*k).choose i)
      (s := Finset.range (3*k+1)) (fun i _ => Nat.zero_le _)
      (show k ∈ Finset.range (3*k+1) from mem_range.mpr (by omega))
    have he := add_pow (1:ℕ) 2 (3*k)
    simp only [Nat.cast_id] at he
    dsimp only at h1
    rw [← he, one_pow, one_mul, show 3*k-k = 2*k by omega] at h1
    exact h1
  calc
    coeff k ≤ 2^(6*k) * (3*k).choose k :=
      Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
    _ = 2^(4*k) * (2^(2*k) * (3*k).choose k) := by
      rw [← mul_assoc, ← pow_add, show 4*k + 2*k = 6*k by omega]
    _ ≤ 2^(4*k) * 3^(3*k) := Nat.mul_le_mul_left _ h
    _ = 432^k := by rw [pow_mul, pow_mul, ← mul_pow]; rfl

private theorem coprod {s : Finset ℕ} {a : ℕ} (hp : ∀ p ∈ s, a.Coprime p) :
    a.Coprime (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [prod_insert hb]
    exact Nat.Coprime.mul_right (hp b (mem_insert_self ..))
      (ih (fun p h => hp p (mem_insert_of_mem h)))

private theorem primes_dvd {s : Finset ℕ} {c : ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ∣ c) : (∏ p ∈ s, p) ∣ c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have ha' := hp a (mem_insert_self ..)
    have hg : a.Coprime (∏ p ∈ s, p) := by
      apply coprod
      intro p h
      rw [ha'.coprime_iff_not_dvd]
      intro had
      rcases (hp p (mem_insert_of_mem h)).eq_one_or_self_of_dvd _ had with he | he
      · exact ha'.ne_one he
      · exact ha (he.symm ▸ h)
    exact hg.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self ..))
      (ih (fun p h => hp p (mem_insert_of_mem h)) (fun p h => hd p (mem_insert_of_mem h)))

theorem shell {k b : ℕ} (hk : 2^b ≤ k)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hl : ∀ p ∈ s, k < p)
    (hu : ∀ p ∈ s, p ≤ 6*k) : 5*b*s.card ≤ 44*k := by
  have hc : 0 < coeff k := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hb : 2^(b*s.card) ≤ 432^k := by
    rw [pow_mul, ← prod_const]
    exact (Finset.prod_le_prod' (fun p h => hk.trans (hl p h).le)).trans
      ((Nat.le_of_dvd hc (primes_dvd hp
        (fun p h => prime_dvd (hp p h) (hl p h) (hu p h)))).trans (coeff_upper k))
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [mul_assoc, mul_comm 5, pow_mul 2 (b*s.card) 5, pow_mul 2 44 k]
  calc
    _ ≤ (432^k)^5 := Nat.pow_le_pow_left hb _
    _ = (432^5)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ ≤ (2^44)^k := Nat.pow_le_pow_left (by decide) _

theorem step {k b n u v : ℕ} (hk : 2^b ≤ k) (hn : n ≤ 6*k)
    (hv : 44*k < 5*b*(v+1))
    (small : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ≤ k) → s.card ≤ u)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hu : ∀ p ∈ s, p ≤ n) :
    s.card ≤ u + v := by
  have hsmall := small (s.filter (· ≤ k))
    (fun p h => hp p (mem_filter.mp h).1) (fun p h => (mem_filter.mp h).2)
  have hbig := shell hk (s.filter (fun p => ¬ p ≤ k))
    (fun p h => hp p (mem_filter.mp h).1)
    (fun p h => Nat.lt_of_not_ge (mem_filter.mp h).2)
    (fun p h => (hu p (mem_filter.mp h).1).trans hn)
  have hh : (s.filter (fun p => ¬ p ≤ k)).card ≤ v := by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_le_of_gt hv) ((Nat.mul_le_mul_left _ h).trans hbig)
  have hsum := card_filter_add_card_filter_not (s := s) (fun p => p ≤ k)
  omega

theorem upper (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hu : ∀ p ∈ s, p ≤ 2^32) :
    s.card ≤ 267084496 := by
  have h0 : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ≤ 552337) →
      s.card ≤ 552337 := by
    intro S hs hu
    have h : S ⊆ Finset.Icc 1 552337 := fun p hp =>
      mem_Icc.mpr ⟨(hs p hp).pos, hu p hp⟩
    exact (card_le_card h).trans (by rw [Nat.card_Icc])
  have h1 := step (n := 3314018) (b := 19) (v := 255819)
    (by decide) (by decide) (by decide) h0
  have h2 := step (n := 19884108) (b := 21) (v := 1388731)
    (by decide) (by decide) (by decide) h1
  have h3 := step (n := 119304648) (b := 24) (v := 7290839)
    (by decide) (by decide) (by decide) h2
  have h4 := step (n := 715827883) (b := 26) (v := 40380034)
    (by decide) (by decide) (by decide) h3
  exact step (n := 2^32) (b := 29) (v := 217216736)
    (by decide) (by decide) (by decide) h4 s hp hu

open MersenneMoments PowerMoments

theorem candidates_lt : (MersenneMoments.candidates 4).length < 2^28 := by
  have hn : (MersenneMoments.candidates 4).Nodup := (Zhou.block_nodup 4).filter _
  have hp (p : ℕ) (h : p ∈ (MersenneMoments.candidates 4).toFinset) : p.Prime := by
    have hx := (Batch.isPrime_iff _).mp (List.mem_filter.mp (List.mem_toFinset.mp h)).2
    exact Nat.prime_def.mpr hx
  have hu (p : ℕ) (h : p ∈ (MersenneMoments.candidates 4).toFinset) : p ≤ 2^32 := by
    have hx := (Zhou.mem_block p 4).mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1
    exact (show p < 2^32 from hx.2).le
  have h := upper _ hp hu
  rw [List.toFinset_card_of_nodup hn] at h
  exact lt_of_le_of_lt h (by decide)

theorem seven_supplied (C : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ i → i ≤ 7 →
      C i % 2^precision 7 i = moment (entries (MersenneMoments.candidates 4)) i % 2^precision 7 i) :
    Zhou.count 4 = 31 ↔ combine (shifts 7) C 0 % 2^28 = 161422277 :=
  MersenneMoments.fourth_residues candidates_lt C hs

theorem count_tests : MixedMoments.CountTests :=
  MixedMoments.tests_of_bound candidates_lt

#print axioms candidates_lt
#print axioms count_tests
#print axioms seven_supplied
#print axioms step
#print axioms upper
#print axioms prime_dvd
#print axioms coeff_upper
#print axioms shell
end CandidateBound
