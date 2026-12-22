import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Coprime factorizations

Among ordered pairs with product n, the prime divisors of the first
factor determine both entries. For n > 1, ordering the two entries by
size gives one representative per unordered pair.
-/

namespace CoprimeFactors

open Finset

def ordered (n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisorsAntidiagonal.filter fun x => x.1.Coprime x.2

def unordered (n : ℕ) : Finset (ℕ × ℕ) :=
  (ordered n).filter fun x => x.1 < x.2

theorem mem_ordered {n : ℕ} {x : ℕ × ℕ} :
    x ∈ ordered n ↔ x.1 * x.2 = n ∧ n ≠ 0 ∧ x.1.Coprime x.2 := by
  rw [ordered, mem_filter, Nat.mem_divisorsAntidiagonal, and_assoc]

theorem mem_unordered {n a b : ℕ} (hn : 1 < n) :
    (a,b) ∈ unordered n ↔ 0 < a ∧ 0 < b ∧ a ≤ b ∧ a * b = n ∧ a.Coprime b := by
  rw [unordered, mem_filter, mem_ordered]
  change (a * b = n ∧ n ≠ 0 ∧ a.Coprime b) ∧ a < b ↔ _
  constructor
  · rintro ⟨⟨hab,h0,h⟩,hlt⟩
    have he : a * b ≠ 0 := hab ▸ h0
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul he), by omega, hlt.le, hab, h⟩
  · rintro ⟨_,_,hle,hab,h⟩
    refine ⟨⟨hab, by omega, h⟩, lt_of_le_of_ne hle ?_⟩
    rintro rfl
    have ha : a = 1 := by simpa [Nat.coprime_iff_gcd_eq_one] using h
    rw [ha, one_mul] at hab
    omega

private def part (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p ^ n.factorization p

private theorem part_support {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (part n s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [part]
  | @insert p s h ih =>
    have hp := hs (mem_insert_self p s)
    have hs' : s ⊆ n.primeFactors := fun _ ha => hs (mem_insert_of_mem ha)
    have hp' := Nat.prime_of_mem_primeFactors hp
    have he : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have hpos : part n s ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun i hi =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs' hi)).ne_zero
    have hx : part n (insert p s) = p ^ n.factorization p * part n s := prod_insert h
    rw [hx, Nat.primeFactors_mul (pow_ne_zero _ hp'.ne_zero) hpos,
      Nat.primeFactors_prime_pow he hp', ih hs', singleton_union]

private theorem recover {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ ordered n) :
    part n x.1.primeFactors = x.1 := by
  obtain ⟨hab,h0,h⟩ := mem_ordered.mp hx
  have ha : x.1 ≠ 0 := left_ne_zero_of_mul (hab ▸ h0)
  calc
    part n x.1.primeFactors = part x.1 x.1.primeFactors := by
      apply prod_congr rfl
      intro p hp
      rw [← hab, Nat.factorization_eq_of_coprime_left h
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
    _ = _ := Nat.prod_factorization_pow_eq_self ha

theorem ordered_card {n : ℕ} (hn : n ≠ 0) :
    (ordered n).card = 2 ^ n.primeFactors.card := by
  rw [← card_powerset]
  refine card_bij (fun x _ => x.1.primeFactors) ?_ ?_ ?_
  · intro x hx
    exact mem_powerset.mpr (Nat.primeFactors_mono ⟨x.2,(mem_ordered.mp hx).1.symm⟩ hn)
  · intro x hx y hy he
    have h₁ := (recover hx).symm.trans ((congrArg (part n) he).trans (recover hy))
    refine Prod.ext h₁ ?_
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal (mem_filter.mp hx).1))
    exact (mem_ordered.mp hx).1.trans (by rw [h₁,(mem_ordered.mp hy).1])
  · intro s hs
    have he := mem_powerset.mp hs
    have ha : part n s * part n (n.primeFactors \ s) = n := by
      rw [mul_comm, part, part, prod_sdiff he]
      exact Nat.prod_factorization_pow_eq_self hn
    refine ⟨(part n s, part n (n.primeFactors \ s)), ?_, part_support he⟩
    refine mem_ordered.mpr ⟨ha,hn,?_⟩
    have h0 : part n s * part n (n.primeFactors \ s) ≠ 0 := ne_of_eq_of_ne ha hn
    apply (Nat.disjoint_primeFactors (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)).mp
    rw [part_support he, part_support sdiff_subset]
    exact sdiff_disjoint.symm

theorem unordered_card {n : ℕ} (hn : 1 < n) :
    (unordered n).card = 2 ^ (n.primeFactors.card - 1) := by
  let s := (ordered n).filter fun x => ¬x.1 < x.2
  have hswap (x : ℕ × ℕ) (hx : x ∈ ordered n) : x.swap ∈ ordered n := by
    obtain ⟨h,h0,hc⟩ := mem_ordered.mp hx
    exact mem_ordered.mpr ⟨(mul_comm x.2 x.1).trans h,h0,hc.symm⟩
  have he : s.card = (unordered n).card := by
    refine card_bij (fun x _ => x.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
    · intro x hx
      obtain ⟨ho,hle⟩ := mem_filter.mp hx
      obtain ⟨hm,h0,hc⟩ := mem_ordered.mp ho
      have hpos : x.1 * x.2 ≠ 0 := hm ▸ h0
      exact (mem_unordered hn).mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos),
        Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos), le_of_not_gt hle,
        (mul_comm x.2 x.1).trans hm, hc.symm⟩
    · intro x hx
      obtain ⟨ho,hlt⟩ := mem_filter.mp hx
      exact ⟨x.swap,mem_filter.mpr ⟨hswap x ho,not_lt_of_ge hlt.le⟩,rfl⟩
  have hsum : (unordered n).card + s.card = (ordered n).card :=
    card_filter_add_card_filter_not (fun x : ℕ × ℕ => x.1 < x.2)
  have hp : 0 < n.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hpow : 2 ^ n.primeFactors.card = 2 ^ (n.primeFactors.card - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [he, ordered_card (by omega), hpow] at hsum
  omega

#print axioms mem_unordered
#print axioms ordered_card
#print axioms unordered_card

end CoprimeFactors
