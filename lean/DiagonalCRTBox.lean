import DiagonalCRTCandidates
import DiagonalCRTShell

/-!
# The signed relations in the quotient

A sum of the classes 12 δₓ [uₓ] is written as a product in the
multiplicative quotient. A negative entry of δ gives a denominator.
-/

namespace Zhou.DiagonalCRT

open Finset

variable {κ : Type*} [Fintype κ] {u : κ → ℕ} {q : ℕ}

/-- Multiplying the labels before or after passing to the quotient
gives the same class. -/
theorem label_class (n : ℕ) (hu : ∀ x, q.Coprime (u x)) (f : κ → ℕ) :
    (ZMod.unitOfCoprime (label u f) (label_coprime hu f).symm : Zhou.Candidates.G n q) =
      ∏ x, (ZMod.unitOfCoprime (u x) (hu x).symm : Zhou.Candidates.G n q) ^ f x := by
  have he : ZMod.unitOfCoprime (label u f) (label_coprime hu f).symm =
      ∏ x, ZMod.unitOfCoprime (u x) (hu x).symm ^ f x := by
    rw [Units.ext_iff, Units.coe_prod, ZMod.coe_unitOfCoprime, label, Nat.cast_prod]
    simp only [Nat.cast_pow, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  rw [he, QuotientGroup.mk_prod]
  simp only [QuotientGroup.mk_pow]

theorem signed_relation [Fact q.Prime] (n : ℕ) (hu : ∀ x, q.Coprime (u x)) (δ : κ → ℤ) :
    (∏ x, (ZMod.unitOfCoprime (u x) (hu x).symm : Zhou.Candidates.G n q) ^ (12 * δ x)) = 1 ↔
      label u (fun x => (δ x).toNat)^(24*n) % q =
      label u (fun x => (-(δ x)).toNat)^(24*n) % q := by
  let f := fun x => (δ x).toNat
  let g := fun x => (-(δ x)).toNat
  let a := ZMod.unitOfCoprime (label u f) (label_coprime hu f).symm
  let b := ZMod.unitOfCoprime (label u g) (label_coprime hu g).symm
  have he : (∏ x, (ZMod.unitOfCoprime (u x) (hu x).symm : Zhou.Candidates.G n q) ^
      (12 * δ x)) = ((a / b : (ZMod q)ˣ) : Zhou.Candidates.G n q)^12 := by
    unfold a b
    let z := fun x => (ZMod.unitOfCoprime (u x) (hu x).symm : Zhou.Candidates.G n q)
    have hdiv : (∏ x, z x ^ f x) / (∏ x, z x ^ g x) = ∏ x, z x ^ f x / z x ^ g x :=
      (prod_div_distrib (s := univ) (fun x => z x ^ f x) (fun x => z x ^ g x)).symm
    rw [QuotientGroup.mk_div, label_class n hu f, label_class n hu g, hdiv, ← prod_pow]
    apply prod_congr rfl
    intro x _
    have hz : (12 : ℤ) * δ x = ((f x * 12 : ℕ) : ℤ) - ((g x * 12 : ℕ) : ℤ) := by
      unfold f g
      omega
    rw [hz, zpow_sub, zpow_natCast, zpow_natCast, pow_mul, pow_mul]
    exact (div_eq_mul_inv ((z x ^ f x)^12) ((z x ^ g x)^12)).symm.trans
      (div_pow (z x ^ f x) (z x ^ g x) 12).symm
  have hn := (Fact.out : q.Prime).coprime_iff_not_dvd.mp (label_coprime hu g)
  rw [he, Zhou.Candidates.class_pow_eq_one, ← pow_mul, show 2*n*12 = 24*n by omega,
    Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_div_eq_div_val]
  unfold a b
  rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h))),
    ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow]

/-- This is exactly the exclusion in the box of signed differences. -/
theorem avoids_iff {G : Finset ℕ} {p : ℕ → ℕ} {d : ℕ}
    (hp : ∀ q ∈ G, Nat.Prime q) (hu : ∀ q ∈ G, ∀ x, q.Coprime (u x)) :
    Avoids G p u d ↔
      ∀ q, ∀ hq : q ∈ G, ∀ δ : κ → ℤ, δ ≠ 0 → (∀ x, (δ x).natAbs ≤ 2 * (d-1)) →
        (∏ x, (ZMod.unitOfCoprime (u x) (hu q hq x).symm : Zhou.Candidates.G (p q) q) ^
          (12 * δ x)) ≠ 1 := by
  unfold Avoids
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  letI : Fact q.Prime := ⟨hp q hq⟩
  apply forall_congr'
  intro δ
  simp only [ne_eq, signed_relation (p q) (hu q hq) δ]

#print axioms label_class
#print axioms signed_relation
#print axioms avoids_iff

end Zhou.DiagonalCRT
