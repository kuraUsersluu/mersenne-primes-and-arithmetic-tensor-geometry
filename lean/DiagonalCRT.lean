import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq

/-!
# A common multiplier for a subset of the candidate primes

Let C be a finite set of odd primes. Once a subset S is specified, choose
one positive odd integer v below twice the product of C. We require
2 v² = 1 modulo each q in S and v = 1 modulo each q in C outside S.
The same v will be used at every entry of the table.
-/

namespace Zhou.DiagonalCRT

open Finset

/-- The product includes the primes outside the selected subset. -/
structure Multiplier (C : Finset ℕ) (v : ℕ) : Prop where
  positive : 1 ≤ v
  bound : v < 2 * ∏ q ∈ C, q
  odd : Odd v
  coprime : v.Coprime (∏ q ∈ C, q)

private theorem residues (a : ℕ → ℕ) (C : Finset ℕ)
    (hp : ∀ q ∈ C, Nat.Prime q) :
    ∃ v : ℕ, v < ∏ q ∈ C, q ∧ ∀ q ∈ C, v ≡ a q [MOD q] := by
  induction C using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert q C hq ih =>
    have prime := hp q (mem_insert_self q C)
    have rest : ∀ r ∈ C, Nat.Prime r := fun r hr => hp r (mem_insert_of_mem hr)
    obtain ⟨v, hv, hv'⟩ := ih rest
    have co : q.Coprime (∏ r ∈ C, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes prime (rest r hr)).mpr (fun he => hq (he ▸ hr))
    let w := Nat.chineseRemainder co (a q) v
    refine ⟨w, ?_, ?_⟩
    · rw [prod_insert hq]
      exact Nat.chineseRemainder_lt_mul co (a q) v prime.ne_zero
        (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le v) hv))
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact w.property.1
      · exact (w.property.2.of_dvd (dvd_prod_of_mem (fun i : ℕ => i) hr)).trans (hv' r hr)

/-- Prescribe any unit residue at each prime of C and 1 modulo 2. -/
theorem odd_representative (C : Finset ℕ) (a : ℕ → ℕ)
    (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2)
    (ha : ∀ q ∈ C, (a q).Coprime q) :
    ∃ v : ℕ, Multiplier C v ∧ ∀ q ∈ C, v ≡ a q [MOD q] := by
  have h₂ : 2 ∉ C := fun h => (hp 2 h).2 rfl
  let b := fun q => if q = 2 then 1 else a q
  have prime : ∀ q ∈ insert 2 C, Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact Nat.prime_two
    · exact (hp q hq).1
  obtain ⟨v, hv, hv'⟩ := residues b _ prime
  rw [prod_insert h₂] at hv
  have ho : Odd v := by
    apply Nat.odd_iff.mpr
    simpa [b, Nat.ModEq] using hv' 2 (mem_insert_self _ _)
  have he : ∀ q ∈ C, v ≡ a q [MOD q] := by
    intro q hq
    simpa only [b, if_neg (hp q hq).2] using hv' q (mem_insert_of_mem hq)
  have hpos : 1 ≤ v := by
    have := Nat.odd_iff.mp ho
    omega
  refine ⟨v, ⟨hpos, hv, ho, ?_⟩, he⟩
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  rw [Nat.coprime_iff_gcd_eq_one, (he q hq).gcd_eq]
  exact ha q hq

/-- If α² = 2 modulo q, then α(q+1)/2 represents the inverse of α. -/
theorem inverse_square {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hsq : ∃ α : ℕ, α^2 % q = 2 % q) :
    ∃ a : ℕ, 2 * a^2 ≡ 1 [MOD q] := by
  obtain ⟨α, hα⟩ := hsq
  change α^2 ≡ 2 [MOD q] at hα
  let t := (q+1)/2
  have ht : 2*t ≡ 1 [MOD q] := by
    have := hq.mod_two_eq_one_iff_ne_two.mpr hodd
    rw [show 2*t = q+1 by unfold t; omega]
    exact Nat.add_modEq_left
  refine ⟨α*t, ?_⟩
  calc
    2 * (α*t)^2 = 2 * α^2 * t^2 := by rw [mul_pow, mul_assoc]
    _ ≡ 2 * 2 * t^2 [MOD q] := (hα.mul_left 2).mul_right _
    _ = (2*t)^2 := by rw [mul_pow, pow_two (2 : ℕ)]
    _ ≡ 1 [MOD q] := by simpa only [one_pow] using ht.pow 2

/-- The choice of v depends on S. No hypothesis on the table is needed. -/
theorem common_multiplier {C S : Finset ℕ}
    (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2) (hS : S ⊆ C)
    (hsq : ∀ q ∈ S, ∃ α : ℕ, α^2 % q = 2 % q) :
    ∃ v : ℕ, Multiplier C v ∧
      (∀ q ∈ S, 2 * v^2 ≡ 1 [MOD q]) ∧
      (∀ q ∈ C, q ∉ S → v ≡ 1 [MOD q]) := by
  have localChoice : ∀ q : ℕ, ∃ a : ℕ,
      (q ∈ S → 2 * a^2 ≡ 1 [MOD q]) ∧ (q ∉ S → a = 1) := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨a, ha⟩ := inverse_square (hp q (hS hq)).1 (hp q (hS hq)).2 (hsq q hq)
      exact ⟨a, fun _ => ha, fun h => (h hq).elim⟩
    · exact ⟨1, fun h => (hq h).elim, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice localChoice
  have co : ∀ q ∈ C, (a q).Coprime q := by
    intro q _
    by_cases hq : q ∈ S
    · apply Nat.coprime_of_mul_modEq_one (2 * a q)
      rw [mul_left_comm, ← pow_two]
      exact (ha q).1 hq
    · rw [(ha q).2 hq]
      exact Nat.coprime_one_left _
  obtain ⟨v, hv, he⟩ := odd_representative C a hp co
  refine ⟨v, hv, ?_, ?_⟩
  · intro q hq
    exact (((he q (hS hq)).pow 2).mul_left 2).trans ((ha q).1 hq)
  · intro q hq hn
    simpa only [(ha q).2 hn] using he q hq

#print axioms odd_representative
#print axioms inverse_square
#print axioms common_multiplier

end Zhou.DiagonalCRT
