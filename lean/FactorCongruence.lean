import PrimeTail

/-!
# Constant multipliers on all primes beyond a bound

Using a coefficient in ZMod m lets every integral residue class occur.
The specialization to base two gives the bound 945 for the count test.
-/

namespace ExponentProducts

variable {a m N p : ℕ} {c : ZMod m}

def Matches (a : ℕ) (c : ZMod m) (p : ℕ) : Prop :=
  c * ((a : ZMod m)^p - 1)^2 = (a : ZMod m)^p

theorem cast_M_mod (ha : 2 ≤ a) (i : ℕ) :
    (M a i : ZMod m) = (a : ZMod m)^i - 1 := by
  have hh : 1 ≤ a ^ i := Nat.pow_pos (by omega)
  simp [M, Nat.cast_sub hh]

private theorem factor (ha : 2 ≤ a) (hp : 0 < p) :
    (a : ZMod m) * ((a : ZMod m)^p - 1)^2 - a^p * ((a : ZMod m) - 1)^2 =
      a * (F a p : ZMod m) := by
  rw [F, Nat.cast_mul, cast_M_mod ha, cast_M_mod ha, pow_succ (a : ZMod m) p]
  have h : (a : ZMod m)^p = a^(p-1)*a := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [h]
  ring

theorem factor_iff (ha : 2 ≤ a) (hu : a.Coprime m)
    (hc : c * ((a : ZMod m) - 1)^2 = a) (hp : 0 < p) :
    Matches a c p ↔ m ∣ F a p := by
  have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hu
  have hx := (IsUnit.mul_iff.mp (hc.symm ▸ hunit : IsUnit (c * ((a : ZMod m)-1)^2))).2
  have mul (x y : ZMod m) :
      x = y ↔ x * ((a : ZMod m)-1)^2 = y * ((a : ZMod m)-1)^2 :=
    ⟨fun h => congrArg (· * ((a : ZMod m)-1)^2) h, hx.mul_right_cancel⟩
  have zero (x : ZMod m) : a * x = 0 ↔ x = 0 :=
    ⟨fun h => hunit.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h,mul_zero]⟩
  rw [Matches, mul, mul_right_comm c, hc, ← sub_eq_zero, factor ha hp, zero,
    ZMod.natCast_eq_zero_iff]

theorem constant (hu : a.Coprime m) (hm : 0 < m)
    (h : ∀ p, p.Prime → N < p → Matches a c p) :
    c * ((a : ZMod m) - 1)^2 = a := by
  obtain ⟨p,hp,hgt,he⟩ := Nat.exists_prime_gt_modEq_one N (Nat.totient_pos.mpr hm).ne'
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ p)).mp he.symm
  have hv := ZMod.pow_totient (ZMod.unitOfCoprime a hu)
  have hv' := congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) hv
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv'
  specialize h p hp hgt
  rwa [Matches, hk, pow_add, pow_mul, hv', one_pow, mul_one, pow_one] at h

theorem prime_congruences (ha : 2 ≤ a) (hu : a.Coprime m) (hm : 0 < m) (hN : 3 ≤ N) :
    (∀ p, p.Prime → N < p → Matches a c p) ↔
      c * ((a : ZMod m) - 1)^2 = a ∧ m ∣ F a 5 := by
  rw [← tail ha hN]
  constructor
  · intro h
    have hc := constant hu hm h
    exact ⟨hc, fun p hp hg => (factor_iff ha hu hc hp.pos).mp (h p hp hg)⟩
  · rintro ⟨hc,h⟩ p hp hg
    exact (factor_iff ha hu hc hp.pos).mpr (h p hp hg)

theorem two_iff (hm : Odd m) (hp : 0 < p) :
    Matches 2 (2 : ZMod m) p ↔ m ∣ F 2 p := by
  apply factor_iff (by decide) (Nat.coprime_two_left.mpr hm) _ hp
  push_cast
  ring

theorem all_primes (hm : Odd m) (hN : 3 ≤ N) :
    (∀ p, p.Prime → N < p → Matches 2 c p) ↔ c = 2 ∧ m ∣ 945 := by
  have hpos : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  rw [prime_congruences (by decide) (Nat.coprime_two_left.mpr hm) hpos hN,
    show F 2 5 = 945 by decide, Nat.cast_ofNat,
    show (2:ZMod m)-1=1 by ring,one_pow,mul_one]

theorem universal (hm : Odd m) (hd : m ∣ 945) (hp : p.Prime) (h : 3 < p) :
    Matches 2 (2 : ZMod m) p :=
  (all_primes hm (N:=3) (le_refl _)).mpr ⟨rfl,hd⟩ p hp h

#print axioms factor_iff
#print axioms constant
#print axioms prime_congruences
#print axioms two_iff
#print axioms all_primes
#print axioms universal

end ExponentProducts
