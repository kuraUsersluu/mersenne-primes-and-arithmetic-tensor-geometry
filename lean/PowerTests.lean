import PrimeArithmetic

/-!
Finite arithmetic in *Power residues in prime pairs and weighted bounds for
Mersenne divisors*. A rational base is reduced modulo q before an order is
taken. An integer representing any such unit can be used for a. The quotient
by the kernel of the (2p)-th power map is represented by the image of this
map. The last two theorems use integer powers with denominators cleared.

The analytic estimates and the splitting-field interpretation are separate
from these finite statements.
-/

namespace PowerTests

open PrimeArithmetic

/-- The least positive exponent giving residue 1. -/
structure IsOrder (a q d : Nat) : Prop where
  positive : 0 < d
  period : a ^ d % q = 1
  least : ∀ n : Nat, 0 < n → a ^ n % q = 1 → d ≤ n

variable {a q p k n d j o : Nat}

private theorem powCongr {b : Nat} (h : a % q = b % q) (r : Nat) :
    a ^ r % q = b ^ r % q := by
  rw [Nat.pow_mod, h, ← Nat.pow_mod]

private theorem powOne (hq : 1 < q) (h : a % q = 1) (r : Nat) :
    a ^ r % q = 1 := by
  rw [Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt hq]

private theorem existsBelow (a q n : Nat) (hn : 0 < n) (h : a ^ n % q = 1) :
    ∃ d, IsOrder a q d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : ∃ j, j < n ∧ 0 < j ∧ a ^ j % q = 1
    · obtain ⟨j, hj, hj', hp⟩ := hsmall
      exact ih j hj hj' hp
    · exact ⟨n, hn, h, fun j hj hp =>
          Nat.le_of_not_gt (fun hlt => hsmall ⟨j, hlt, hj, hp⟩)⟩

/-- Every unit at a prime has an order. -/
theorem existsOrder (hq : Prime q) (ha : ¬q ∣ a) : ∃ d, IsOrder a q d :=
  existsBelow a q (q - 1) (Nat.sub_pos_of_lt hq.1) (fermat hq ha)

/-- Euclidean division by the least period gives the exact order criterion. -/
theorem IsOrder.pow_iff (hd : IsOrder a q d) (hq : 1 < q) (n : Nat) :
    a ^ n % q = 1 ↔ d ∣ n := by
  constructor
  · intro h
    have hp : a ^ (n % d) % q = 1 := by
      have hh := powOne hq hd.period (n / d)
      rw [← Nat.pow_mul] at hh
      have he : (a ^ (n % d) * a ^ (d * (n / d))) % q =
          (a ^ (n % d) * 1) % q :=
        modTimes rfl (show a ^ (d * (n / d)) % q = 1 % q by
          rw [Nat.mod_eq_of_lt hq, hh])
      rw [← Nat.pow_add, Nat.mod_add_div, h, Nat.mul_one] at he
      exact he.symm
    apply Nat.dvd_of_mod_eq_zero
    by_cases hz : n % d = 0
    · exact hz
    · exact (Nat.not_le_of_gt (Nat.mod_lt n hd.positive)
        (hd.least _ (Nat.pos_of_ne_zero hz) hp)).elim
  · rintro ⟨t, rfl⟩
    rw [Nat.pow_mul]
    exact powOne hq hd.period t

private theorem reducedDvd (hd : 0 < d) (r j : Nat) :
    d ∣ r * j ↔ d / d.gcd r ∣ j := by
  have hg := Nat.gcd_pos_of_pos_left r hd
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hh : d ∣ r * j ↔ d / d.gcd r ∣ (r / d.gcd r) * j := by
    rw [← Nat.mul_dvd_mul_iff_left (b := d / d.gcd r) hg, ← Nat.mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left d r),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)]
  exact hh.trans ⟨hc.dvd_of_dvd_mul_left, fun h =>
    Nat.dvd_trans h (Nat.dvd_mul_left j _)⟩

/-- The order of the class [a] in the quotient is the ordinary order
of a^(2p), equal to d / gcd(d,2p). The same proof works for any r. -/
theorem IsOrder.power (hd : IsOrder a q d) (hq : 1 < q) (r : Nat) :
    IsOrder (a ^ r) q (d / d.gcd r) := by
  have he (j : Nat) : (a ^ r) ^ j % q = 1 ↔ d / d.gcd r ∣ j := by
    rw [← Nat.pow_mul, hd.pow_iff hq, reducedDvd hd.positive]
  exact ⟨Nat.div_pos (Nat.le_of_dvd hd.positive (Nat.gcd_dvd_left d r))
           (Nat.gcd_pos_of_pos_left r hd.positive),
         (he _).mpr (Nat.dvd_refl _),
         fun j hj hp => Nat.le_of_dvd hj ((he j).mp hp)⟩

/-- If an odd prime ℓ other than p is missing from the projected order,
it gives the power congruence in the proof of the small-order estimate. -/
theorem missingPrime {ℓ : Nat} (hq : Prime q) (ha : ¬q ∣ a)
    (ho : IsOrder (a ^ (2*p)) q o) (hℓ : Prime ℓ)
    (hdiv : ℓ ∣ q - 1) (hp : ¬ℓ ∣ 2*p) (hmiss : ¬ℓ ∣ o) :
    a ^ ((q - 1) / ℓ) % q = 1 := by
  obtain ⟨r, hr⟩ := existsOrder hq ha
  have hrq := (hr.pow_iff hq.1 _).mp (fermat hq ha)
  have hro : r ∣ 2*p*o :=
    (hr.pow_iff hq.1 _).mp (by rw [Nat.pow_mul]; exact ho.period)
  have hcop : ℓ.Coprime r := by
    apply coprime_of_prime hℓ
    intro h
    exact hmiss ((coprime_of_prime hℓ hp).dvd_of_dvd_mul_left (Nat.dvd_trans h hro))
  exact (hr.pow_iff hq.1 _).mpr ((Nat.dvd_div_iff_mul_dvd hdiv).mpr
    (hcop.mul_dvd_of_dvd_of_dvd hdiv hrq))

def primeProduct : List Nat → Nat
  | [] => 1
  | t :: s => t * primeProduct s

private theorem coprimeProd {ℓ : Nat} (hℓ : Prime ℓ) (s : List Nat)
    (hs : ∀ t ∈ s, Prime t) (hf : ℓ ∉ s) : ℓ.Coprime (primeProduct s) := by
  induction s with
  | nil => exact Nat.coprime_one_right _
  | cons t s ih =>
    rw [List.mem_cons, not_or] at hf
    rw [primeProduct]
    apply Nat.Coprime.mul_right
    · apply coprime_of_prime hℓ
      intro h
      have hlt := hℓ.1
      exact (hs t (by simp) |>.2 ℓ h).elim (fun _ => by omega) hf.1
    · exact ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hf.2

/-- The product in the theorem on simultaneous orders. Each factor is
used once. No independence assumption on the power tests is needed. -/
theorem productDvdOrder (hq : Prime q) (ha : ¬q ∣ a)
    (ho : IsOrder (a ^ (2*p)) q o) (s : List Nat) (hs : s.Nodup)
    (ht : ∀ ℓ ∈ s, Prime ℓ ∧ ℓ ∣ q - 1 ∧ ¬ℓ ∣ 2*p ∧
                         a ^ ((q - 1) / ℓ) % q ≠ 1) :
    primeProduct s ∣ o := by
  induction s with
  | nil => exact Nat.one_dvd _
  | cons ℓ s ih =>
    have he := ht ℓ (by simp)
    have ht' := fun t h => ht t (List.mem_cons_of_mem ℓ h)
    rw [List.nodup_cons] at hs
    have hcop := coprimeProd he.1 s (fun t h => (ht' t h).1) hs.1
    rw [primeProduct]
    apply hcop.mul_dvd_of_dvd_of_dvd _ (ih hs.2 ht')
    by_cases h : ℓ ∣ o
    · exact h
    · exact (he.2.2.2 (missingPrime hq ha ho he.1 he.2.1 he.2.2.1 h)).elim

/-- The Mersenne divisor criterion in natural-number arithmetic. -/
theorem mersenne_iff (hq : 1 < q) : q ∣ 2^p - 1 ↔ 2^p % q = 1 := by
  constructor
  · intro hd
    obtain ⟨t, ht⟩ := hd
    have hpos := Nat.two_pow_pos p
    have he : 2^p = 1 + q*t := by omega
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  · intro h
    exact dvd_sub_of_mod_eq (show 1 % q = 2^p % q by rw [h, Nat.mod_eq_of_lt hq])

/-- A Mersenne divisor has projected order one. -/
theorem divisorOrder (hq : 1 < q) (hd : q ∣ 2^p - 1) :
    IsOrder (2 ^ (2*p)) q 1 := by
  refine ⟨Nat.zero_lt_one, ?_, fun _ h _ => h⟩
  rw [Nat.pow_one, Nat.mul_comm, Nat.pow_mul]
  exact powOne hq ((mersenne_iff hq).mp hd) 2

/-- In *Small prime factors of the multipliers*, the target class is
that of the inverse of α, where α² = 2. The left side represents
[α·(a/b)] = 0 via the 2p-th power map. Both sides are cleared of
denominators. The identity holds even without the unit restrictions. -/
theorem targetCriterion {α b : Nat} (hr : α^2 % q = 2 % q) :
    (α*a)^(2*p) % q = b^(2*p) % q ↔
      (2*a^2)^p % q = (b^2)^p % q := by
  rw [Nat.pow_mul, Nat.pow_mul b, Nat.mul_pow]
  rw [powCongr (modTimes hr (show a^2 % q = a^2 % q from rfl)) p]

/-- Passing the n-th power test is necessary for Mersenne divisibility.
Primality is not needed once q = k*p+1 is given. -/
theorem powerTest (hq : 1 < q) (hpair : q = k*p+1) (hn : n ∣ k)
    (hd : q ∣ 2^p - 1) : 2 ^ ((q-1)/n) % q = 1 := by
  have hpow := (mersenne_iff hq).mp hd
  obtain ⟨j, rfl⟩ := hn
  have hnpos : 0 < n := by
    by_cases h : n = 0
    · simp [h] at hpair
      omega
    · omega
  have hquot : (q-1)/n = p*j := by
    rw [hpair, Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_div_cancel_left _ hnpos,
        Nat.mul_comm]
  rw [hquot, Nat.pow_mul]
  exact powOne hq hpow j

/-- With n = 2d and w = a/b this tests (2*w^(2d))^p = 1.
It applies to all rational labels simultaneously, including d = 12. -/
theorem rationalPowerTest {b : Nat} (hq : Prime q) (hpair : q = k*p+1)
    (hn : n ∣ k) (ha : ¬q ∣ a) (hb : ¬q ∣ b)
    (hit : (2 * a^n)^p % q = (b^n)^p % q) :
    2 ^ ((q-1)/n) % q = 1 := by
  obtain ⟨t, rfl⟩ := hn
  have hnpos : 0 < n := by
    by_cases h : n = 0
    · simp [h] at hpair
      have := hq.1
      omega
    · omega
  have he : n * (p*t) = q - 1 := by
    rw [Nat.mul_comm p, ← Nat.mul_assoc, hpair, Nat.add_sub_cancel]
  have heq : (q-1)/n = p*t := by rw [← he, Nat.mul_div_cancel_left _ hnpos]
  have hh := powCongr hit t
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow,
      ← Nat.pow_mul, ← Nat.pow_mul, he, fermat hq hb,
      Nat.mul_mod, fermat hq ha, Nat.mul_one, Nat.mod_mod] at hh
  rwa [heq]

/-- The congruence is equivalent to d dividing the exponent of a
square root of 2 in a generator, as in the theorem with n = 24. -/
theorem generatorCriterion {g : Nat} (hq : 1 < q)
    (hg : IsOrder g q (q-1)) (hroot : (g^j)^2 % q = 2 % q)
    (hd : 2*d ∣ q-1) :
    2 ^ ((q-1)/(2*d)) % q = 1 ↔ d ∣ j := by
  let t := (q-1)/(2*d)
  have hfac : 2*d*t = q-1 := Nat.mul_div_cancel' hd
  have ht : 0 < t := by
    by_cases hz : t = 0
    · rw [hz, Nat.mul_zero] at hfac
      omega
    · exact Nat.pos_of_ne_zero hz
  change 2 ^ t % q = 1 ↔ d ∣ j
  rw [← powCongr hroot t, ← Nat.pow_mul, ← Nat.pow_mul, hg.pow_iff hq]
  rw [← Nat.mul_assoc j, ← hfac, Nat.mul_comm j, Nat.mul_dvd_mul_iff_right ht,
      Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)]

/-- Under the generator and square-root hypotheses, the power test
is equivalent to the existence of a rational class representative.
In the forward direction the proof constructs the fraction explicitly. -/
theorem rationalCriterion {g : Nat} (hq : Prime q) (hpair : q = k*p+1)
    (hg : IsOrder g q (q-1)) (hunit : ¬q ∣ g) (hroot : (g^j)^2 % q = 2 % q)
    (hd : 2*d ∣ k) :
    2 ^ ((q-1)/(2*d)) % q = 1 ↔
      ∃ a b : Nat, ¬q ∣ a ∧ ¬q ∣ b ∧
        (2 * a^(2*d))^p % q = (b^(2*d))^p % q := by
  constructor
  · intro h
    have hq' : 2*d ∣ q-1 := by
      rw [hpair, Nat.add_sub_cancel]
      exact Nat.dvd_trans hd (Nat.dvd_mul_right k p)
    obtain ⟨s, hs⟩ := (generatorCriterion hq.1 hg hroot hq').mp h
    refine ⟨1, g^s, ?_, ?_, ?_⟩
    · intro hdiv
      exact Nat.not_le_of_gt hq.1 (Nat.le_of_dvd (by decide) hdiv)
    · intro hdiv
      have he := ((coprime_of_prime hq hunit).pow_right s).eq_one_of_dvd hdiv
      have := hq.1
      omega
    · have he : s * (2*d) = j * 2 := by
        rw [hs, Nat.mul_comm s, Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
      rw [Nat.one_pow, Nat.mul_one, ← Nat.pow_mul g s, he, Nat.pow_mul g j]
      exact powCongr hroot.symm p
  · rintro ⟨a, b, ha, hb, hit⟩
    exact rationalPowerTest hq hpair hd ha hb hit

#print axioms existsOrder
#print axioms IsOrder.pow_iff
#print axioms IsOrder.power
#print axioms missingPrime
#print axioms productDvdOrder
#print axioms mersenne_iff
#print axioms divisorOrder
#print axioms targetCriterion
#print axioms powerTest
#print axioms rationalPowerTest
#print axioms generatorCriterion
#print axioms rationalCriterion
private theorem IsOrder.injBelow (hd : IsOrder a q d) (hq : 1 < q)
    (ha : q.Coprime a) {m n : Nat} (hm : m < d) (hn : n < d)
    (he : a ^ m % q = a ^ n % q) : m = n := by
  have half (x y : Nat) (hxy : x ≤ y) (hy : y < d)
      (h : a ^ x % q = a ^ y % q) : x = y := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hc : a^r * a^x % q = 1 * a^x % q := by
      rw [← Nat.pow_add, Nat.add_comm, Nat.one_mul, h]
    have ht := cancelMod (ha.pow_right x) hc
    rw [Nat.mod_eq_of_lt hq] at ht
    have hr := Nat.eq_zero_of_dvd_of_lt ((hd.pow_iff hq _).mp ht)
      (show r < d by omega)
    omega
  rcases Nat.le_total m n with h | h
  · exact half m n h hn he
  · exact (half n m h hm he.symm).symm

private theorem coprimeTwo (hq : Prime q) (hodd : 2 < q) : q.Coprime 2 :=
  coprime_of_prime hq (fun h => Nat.not_le_of_gt hodd (Nat.le_of_dvd (by decide) h))

private theorem timesPower (x y r : Nat) :
    (2 ^ x * 2 ^ y) ^ r = (2 ^ r : Nat) ^ (x + y) := by
  rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

/-- Write 2^i as 2^(max(i,0))/2^(max(-i,0)). Equality in the quotient
means equality of the 2p-th powers after clearing these denominators. -/
theorem signedDistinct {i j : Int} {N : Nat} (hq : Prime q) (hodd : 2 < q)
    (ho : IsOrder (2 ^ (2*p)) q o) (hsize : 2*N < o)
    (hi : -(N : Int) ≤ i ∧ i ≤ N) (hj : -(N : Int) ≤ j ∧ j ≤ N)
    (hne : i ≠ j) :
    (2 ^ i.toNat * 2 ^ (-j).toNat) ^ (2*p) % q ≠
    (2 ^ j.toNat * 2 ^ (-i).toNat) ^ (2*p) % q := by
  intro h
  rw [timesPower, timesPower] at h
  have he := ho.injBelow hq.1 ((coprimeTwo hq hodd).pow_right (2*p))
    (by omega) (by omega) h
  omega

/-- For the same signed range, (2^(2i+1))^p is never 1.
This is the rational congruence with the denominator cleared. -/
theorem signedAvoid {i : Int} {N : Nat} (hq : Prime q) (hodd : 2 < q)
    (ho : IsOrder (2 ^ (2*p)) q o) (hsize : 2*N+1 < o)
    (hi : -(N : Int) ≤ i ∧ i ≤ N) :
    (2 * (2 ^ i.toNat)^2)^p % q ≠ ((2 ^ (-i).toNat)^2)^p % q := by
  intro h
  have hs := powCongr h 2
  have hl : 2 * (2 ^ i.toNat : Nat)^2 = 2 ^ (1 + i.toNat*2) := by
    rw [Nat.pow_add, Nat.pow_one, Nat.pow_mul]
  have hr : (2 ^ (-i).toNat : Nat)^2 = 2 ^ ((-i).toNat*2) :=
    (Nat.pow_mul _ _ _).symm
  have rearrange (n : Nat) : ((2 ^ n : Nat) ^ p) ^ 2 = (2 ^ (2*p) : Nat) ^ n := by
    rw [← Nat.pow_mul, Nat.mul_comm p, ← Nat.pow_mul, Nat.mul_comm n, Nat.pow_mul]
  rw [hl, hr, rearrange, rearrange] at hs
  have he := ho.injBelow hq.1 ((coprimeTwo hq hodd).pow_right (2*p))
    (by omega) (by omega) hs
  omega

#print axioms signedDistinct
#print axioms signedAvoid

end PowerTests
