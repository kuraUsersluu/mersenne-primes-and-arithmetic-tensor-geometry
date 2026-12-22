import DiagonalCRTPowers
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The equal-norm construction

A vector f of exponents gives the product of the powers u x ^ f x.
The two lists of labels in the table both use the twelfth powers
of these products. Repeated choices among the u x are allowed.
-/

namespace Zhou.DiagonalCRT

open Finset

variable {κ ι : Type*} [Fintype κ]

/-- Distinct points of one sphere contain no nonconstant progression. -/
theorem sphere_midpoint {a : ι → κ → ℕ} (hinj : Function.Injective a)
    (hnorm : ∀ i j, (∑ x, (a i x)^2) = ∑ x, (a j x)^2)
    {i j h : ι} (he : ∀ x, a i x + a j x = a h x + a h x) :
    i = j ∧ j = h := by
  have norm (r t : ι) : (∑ x, (a r x : ℤ)^2) = ∑ x, (a t x : ℤ)^2 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using
      congrArg (fun n : ℕ => (n : ℤ)) (hnorm r t)
  have hs : (∑ x, ((a i x : ℤ) - a j x)^2) = 0 := by
    calc
      _ = ∑ x, (2 * (a i x : ℤ)^2 + 2 * (a j x : ℤ)^2 - 4 * (a h x : ℤ)^2) := by
        refine sum_congr rfl fun x _ => ?_
        have hx : (a i x : ℤ) + a j x = 2 * a h x := by
          have := he x
          omega
        rw [show 4 * (a h x : ℤ)^2 = (2 * (a h x : ℤ))^2 by ring, ← hx]
        ring
      _ = 0 := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
          norm i h, norm j h]
        ring
  have hzero := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun x => ((a i x : ℤ) - a j x)^2) (fun _ _ => sq_nonneg _)).mp hs
  have hij : i = j := by
    apply hinj
    funext x
    have := eq_zero_of_pow_eq_zero (hzero x (mem_univ _))
    omega
  subst i
  exact ⟨rfl, hinj (funext fun x => by have := he x; omega)⟩

def label (u f : κ → ℕ) : ℕ := ∏ x, u x ^ f x

theorem label_add (u f g : κ → ℕ) :
    label u (fun x => f x + g x) = label u f * label u g := by
  simp only [label, pow_add, prod_mul_distrib]

variable {u : κ → ℕ} {q d : ℕ} {p : ℕ → ℕ} {G : Finset ℕ}

theorem label_coprime (hu : ∀ x, q.Coprime (u x)) (f : κ → ℕ) :
    q.Coprime (label u f) :=
  Nat.coprime_prod_right_iff.mpr fun x _ => (hu x).pow_right (f x)

/-- The exclusion in the box of signed differences. Splitting δ into
its positive and negative parts clears the denominator. -/
def Avoids (G : Finset ℕ) (p : ℕ → ℕ) (u : κ → ℕ) (d : ℕ) : Prop :=
  ∀ q ∈ G, ∀ δ : κ → ℤ, δ ≠ 0 → (∀ x, (δ x).natAbs ≤ 2 * (d-1)) →
    label u (fun x => (δ x).toNat)^(24*p q) % q ≠
      label u (fun x => (-(δ x)).toNat)^(24*p q) % q

/-- Cancel the common factor when two products have equal powers.
The difference of their exponent vectors fits in the prescribed box. -/
theorem Avoids.unique (havoid : Avoids G p u d) (hq : q ∈ G)
    (hu : ∀ x, q.Coprime (u x)) {f g : κ → ℕ}
    (hf : ∀ x, f x ≤ 2 * (d-1)) (hg : ∀ x, g x ≤ 2 * (d-1))
    (he : label u f ^ (24*p q) % q = label u g ^ (24*p q) % q) :
    ∀ x, f x = g x := by
  let δ := fun x => (f x : ℤ) - g x
  have hb (x : κ) : (δ x).natAbs ≤ 2 * (d-1) := by
    have := hf x
    have := hg x
    unfold δ
    omega
  have hprod : label u g * label u (fun x => (δ x).toNat) =
      label u f * label u (fun x => (-(δ x)).toNat) := by
    rw [← label_add, ← label_add]
    congr 1
    funext x
    unfold δ
    omega
  have he' : label u f ^ (24*p q) ≡ label u g ^ (24*p q) [MOD q] := he
  have heq : label u (fun x => (δ x).toNat)^(24*p q) ≡
      label u (fun x => (-(δ x)).toNat)^(24*p q) [MOD q] := by
    apply Nat.ModEq.cancel_left_of_coprime ((label_coprime hu g).pow_right (24*p q))
    rw [← mul_pow, hprod, mul_pow]
    exact he'.mul_right _
  have hz : δ = 0 := by
    by_contra hn
    exact havoid q hq δ hn hb heq
  intro x
  have hδ : (f x : ℤ) - g x = 0 := congrFun hz x
  omega

/-- The exclusion of the short relations suffices for every triple
from the same sphere, including triples with two equal indices. -/
theorem Avoids.separates (havoid : Avoids G p u d) (hu : ∀ q ∈ G, ∀ x, q.Coprime (u x))
    {a : ι → κ → ℕ} (hinj : Function.Injective a) (hd : ∀ i x, a i x < d)
    (hnorm : ∀ i j, (∑ x, (a i x)^2) = ∑ x, (a j x)^2) :
    ∀ q ∈ G, ∀ i j h,
      (label u (a i) * label u (a j))^(24*p q) % q =
      (label u (a h) * label u (a h))^(24*p q) % q → i = j ∧ j = h := by
  intro q hq i j h he
  rw [← label_add, ← label_add] at he
  have bound (r t : ι) (x : κ) : a r x + a t x ≤ 2 * (d-1) := by
    have := hd r x
    have := hd t x
    omega
  exact sphere_midpoint hinj hnorm
    (havoid.unique hq (hu q hq) (bound i j) (bound h h) he)

#print axioms sphere_midpoint
#print axioms label_add
#print axioms label_coprime
#print axioms Avoids.unique
#print axioms Avoids.separates

end Zhou.DiagonalCRT
