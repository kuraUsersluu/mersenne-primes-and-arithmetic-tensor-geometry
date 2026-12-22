import FiniteModuli
import Segments

/-!
# Three exponents in the interval for Z₄

The modulus computation uses small gcds of the indices. Only the last
theorem needs primality of the three Mersenne numbers, as opposed to
primality of the indices. Its three explicit inputs are the positive
results produced by the interval driver.
-/

namespace ExponentProducts

variable {m : ℕ} {c : ZMod m}

theorem gcd_three :
    (pair 86243 110503).gcd (pair 86243 132049) = 945 := by
  have h := gcd_products 2 (show Nat.gcd 24260 196746 = 2 by decide)
    (show Nat.gcd 45806 218292 = 2 by decide)
  rw [show Nat.gcd 24260 45806 = 2 by decide, show Nat.gcd 24260 218292 = 4 by decide,
      show Nat.gcd 196746 45806 = 2 by decide, show Nat.gcd 196746 218292 = 6 by decide] at h
  unfold pair
  rw [show 110503 - 86243 = (24260 : ℕ) by decide, show 110503 + 86243 = (196746 : ℕ) by decide,
      show 132049 - 86243 = (45806 : ℕ) by decide, show 132049 + 86243 = (218292 : ℕ) by decide]
  rw [h]
  decide

private theorem small_prime (p : ℕ) (hp : 2 ≤ p) (hs : p < 364 * 364)
    (h : ∀ t : Fin 364, 2 ≤ t.val → ¬t.val ∣ p) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  exact ⟨hp, fun i hi his => h ⟨i,lt_of_le_of_lt his (Nat.sqrt_lt.mpr hs)⟩ hi⟩

set_option maxRecDepth 3500 in
theorem three (hm : Odd m) :
    (Matches 2 c 86243 ∧ Matches 2 c 110503 ∧ Matches 2 c 132049) ↔
      c = 2 ∧ m ∣ 945 := by
  have hp := small_prime 86243 (by decide) (by decide) (by decide +kernel)
  have hq' := small_prime 110503 (by decide) (by decide) (by decide +kernel)
  have hr' := small_prime 132049 (by decide) (by decide) (by decide +kernel)
  constructor
  · rintro ⟨h,hq,hr⟩
    have hd := Nat.dvd_gcd ((at_second hm (by decide : 86243 ≤ 110503) h).mp hq)
      ((at_second hm (by decide : 86243 ≤ 132049) h).mp hr)
    rw [gcd_three] at hd
    exact ⟨unique hm h (universal hm hd hp (by decide)),hd⟩
  · rintro ⟨rfl,hd⟩
    exact ⟨universal hm hd hp (by decide),
      universal hm hd hq' (by decide),
      universal hm hd hr' (by decide)⟩

theorem period_dvd (hd : m ∣ 945) : orderOf (2 : ZMod m) ∣ 36 := by
  have h : (1 : ℕ) ≡ 2^36 [MOD m] :=
    (Nat.modEq_iff_dvd' (by decide)).mpr (hd.trans (by decide))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_two] at h
  exact orderOf_dvd_of_pow_eq_one h.symm

private theorem exact_order {n : ℕ} (hd : n ∣ 945)
    (h12 : 2^12 % n ≠ 1 % n) (h18 : 2^18 % n ≠ 1 % n) :
    orderOf (2 : ZMod n) = 36 := by
  have h := period_dvd hd
  have non (e : ℕ) (h' : 2^e % n ≠ 1 % n) : ¬orderOf (2 : ZMod n) ∣ e := by
    intro he
    have hh : (2 : ZMod n)^e = 1 := orderOf_dvd_iff_pow_eq_one.mp he
    apply h'
    change (2:ℕ)^e ≡ 1 [MOD n]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_two]
    exact hh
  have check : ∀ j : Fin 37, j.val ∣ 36 → ¬j.val ∣ 12 → ¬j.val ∣ 18 → j.val = 36 :=
    by decide +kernel
  exact check ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h (non 12 h12) (non 18 h18)

theorem periods :
    orderOf (2 : ZMod 135) = 36 ∧ orderOf (2 : ZMod 945) = 36 :=
  ⟨exact_order (by decide) (by decide) (by decide),
   exact_order (by decide) (by decide) (by decide)⟩

set_option maxRecDepth 4096 in
/-- For a divisor of 945, an order smaller than 36 divides 12 or 18. -/
theorem full_period (hd : m ∣ 945) : orderOf (2 : ZMod m) = 36 ↔ 135 ∣ m := by
  have chk : ∀ t : Fin 946, t.val ∣ 945 →
      (135 ∣ t.val ↔ (2^12 % t.val ≠ 1 % t.val ∧ 2^18 % t.val ≠ 1 % t.val)) :=
    by decide +kernel
  have hv := chk ⟨m,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
  rw [hv]
  refine ⟨fun h => ?_, fun h => exact_order hd h.1 h.2⟩
  have ne (k : ℕ) (hk : ¬36 ∣ k) : 2^k % m ≠ 1 % m := by
    intro e
    change (2:ℕ)^k ≡ 1 [MOD m] at e
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_two] at e
    exact hk (h ▸ orderOf_dvd_of_pow_eq_one e)
  exact ⟨ne _ (by decide), ne _ (by decide)⟩

theorem hit_prime_index {p : ℕ} (hp : 3 < p) (h : Zhou.hit p = true) : p.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨by omega, ?_⟩
  intro d hdp hd
  have h0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  by_contra hc
  obtain ⟨hv,hl,hu⟩ := Segments.factor_exponent (by omega : 1 < d) hdp hd
  exact ((Zhou.hit_iff _).mp h).2 _ hu hl hv

theorem interval (hp : Zhou.hit 86243 = true) (hq : Zhou.hit 110503 = true)
    (hr : Zhou.hit 132049 = true) (hm : Odd m) :
    (∀ p, 65536 < p → p < 2^32 → Zhou.hit p = true → Matches 2 c p) ↔
      c = 2 ∧ m ∣ 945 := by
  constructor
  · intro h
    exact (three hm).mp ⟨h _ (by decide) (by decide) hp, h _ (by decide) (by decide) hq,
      h _ (by decide) (by decide) hr⟩
  · rintro ⟨rfl,hd⟩ p h _ hit
    exact universal hm hd (hit_prime_index (by omega) hit) (by omega)

#print axioms gcd_three
#print axioms three
#print axioms period_dvd
#print axioms periods
#print axioms full_period
#print axioms hit_prime_index
#print axioms interval

end ExponentProducts
