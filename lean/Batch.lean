import ProductCount
import PrimeArithmetic
import ZhouCounts

/-!
An exact gcd of two products over all integers in a dyadic interval.
The Lucas–Lehmer sequence and its two number-theoretic lemmas are parameters.
Neither distinctness nor primality of the exponents is assumed.
-/

namespace Batch

open ProductCount PrimeArithmetic
open Zhou (hit)

def Q (s : Nat → Nat) : List Nat → Nat
  | [] => 1
  | d :: ds => s (d - 2) * Q s ds

theorem isPrime_iff (n : Nat) : Zhou.isPrime n = true ↔ Prime n := by
  simp only [Zhou.isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h, fun d hd => ?_⟩
    have hl := Nat.le_of_dvd (by omega : 0 < n) hd
    have hn : d ≠ 0 := by rintro rfl; simp at hd; omega
    by_cases h1 : d = 1
    · exact .inl h1
    · by_cases he : d = n
      · exact .inr he
      · exact (h' d (by omega) (by omega) hd).elim
  · rintro ⟨h,h'⟩
    refine ⟨h, fun d hl hd hdiv => ?_⟩
    rcases h' d hdiv with he | he <;> omega

theorem hit_prime (n : Nat) : hit n = true ↔ Prime (M n) := isPrime_iff _

theorem has_prime (n : Nat) (hn : 1 < n) : ∃ q, Prime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro h
      apply hp
      refine ⟨hn, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact .inl h1
      · exact .inr (Classical.byContradiction fun h2 => h ⟨d,hd,h1,h2⟩)
    obtain ⟨d,hd,h1,h2⟩ := hex
    have hl := Nat.le_of_dvd (by omega : 0 < n) hd
    have hn0 : d ≠ 0 := by rintro rfl; simp at hd; omega
    obtain ⟨q,hq,hqd⟩ := ih d (by omega) (by omega)
    exact ⟨q,hq,Nat.dvd_trans hqd hd⟩

/-- A proper factor ±1 modulo 2^A forces n ≥ 2A. -/
theorem rigid {A n q : Nat} (ha : A ≤ n) (hb : n < 2*A)
    (hq : 1 < q) (hd : q ∣ M n) (hs : 2^A ∣ q-1 ∨ 2^A ∣ q+1) :
    q = M n := by
  have p0 := Nat.two_pow_pos n
  have p1 : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have pv : 2^n < 2^A * 2^A := by
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have dx : 2^A ∣ 2^n := Nat.pow_dvd_pow _ ha
  unfold M at hd ⊢
  obtain ⟨c,hc⟩ := hd
  by_cases he : c = 1
  · rw [he,Nat.mul_one] at hc
    exact hc.symm
  have h0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have hc1 : 1 < c := by omega
  have hqc : c ≤ q*c := by simpa using Nat.mul_le_mul_right c (show 1 ≤ q by omega)
  have hq1 : 1 ≤ 2^A := Nat.two_pow_pos _
  rcases hs with hs | hs
  · have dc := Nat.dvd_mul_right_of_dvd hs c
    rw [Nat.sub_mul, Nat.one_mul] at dc
    have dc' := Nat.dvd_sub dx dc
    rw [show 2^n - (q*c-c) = c+1 by omega] at dc'
    have h1 := Nat.le_of_dvd (by omega : 0 < q-1) hs
    have h2 := Nat.le_of_dvd (by omega : 0 < c+1) dc'
    have h3 := Nat.mul_le_mul (show 2^A+1 ≤ q by omega) (show 2^A-1 ≤ c by omega)
    rw [Nat.add_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul] at h3
    omega
  · have dc := Nat.dvd_mul_right_of_dvd hs c
    rw [Nat.add_mul, Nat.one_mul] at dc
    have dc' := Nat.dvd_sub dc dx
    rw [show q*c+c-2^n = c-1 by omega] at dc'
    have h1 := Nat.le_of_dvd (by omega : 0 < q+1) hs
    have h2 := Nat.le_of_dvd (by omega : 0 < c-1) dc'
    have h3 := Nat.mul_le_mul (show 2^A+1 ≤ c by omega) (show 2^A-1 ≤ q by omega)
    rw [Nat.add_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul, Nat.mul_comm c q] at h3
    omega

variable (s : Nat → Nat)
  (h0 : s 0 = 4)
  (hs : ∀ j, s (j+1) = (s j)^2-2)
  (hl : ∀ {q j : Nat}, Prime q → 3 < q → q ∣ s j →
    2^(j+2) ∣ q-1 ∨ 2^(j+2) ∣ q+1)
  (hr : ∀ {p : Nat}, 2 < p → Prime (2^p-1) → 2^p-1 ∣ s (p-2))

include h0 hs in
theorem s_mod_three (j : Nat) :
    4 ≤ s j ∧ (s j % 3 = 1 ∨ s j % 3 = 2) := by
  induction j with
  | zero => rw [h0]; decide
  | succ j ih =>
    have hsq : 16 ≤ (s j)^2 := Nat.pow_le_pow_left ih.1 2
    have hm : (s j)^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases ih.2 with h | h <;> rw [h] <;> decide
    rw [hs]
    omega

include h0 hs hl in
theorem miss_coprime {A n d : Nat} (ha : 3 ≤ A) (hn : A ≤ n) (hn' : n < 2*A)
    (hd : A ≤ d) (hfalse : hit n = false) : (M n).Coprime (s (d-2)) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hc'
  have hm : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hc0 : c ≠ 0 := by rintro rfl; simp [M] at hc; omega
  by_cases h1 : c = 1
  · exact h1
  obtain ⟨q,hq,hqc⟩ := has_prime c (by omega)
  have hqm := Nat.dvd_trans hqc hc
  have hqs := Nat.dvd_trans hqc hc'
  have hq1 := hq.1
  have hq3 : 3 < q := by
    by_cases h2 : q = 2
    · subst q
      have h0' := Nat.mod_eq_zero_of_dvd hqm
      have hm0 : 2 ∣ 2^n := Nat.pow_dvd_pow 2 (show 1 ≤ n by omega)
      have := Nat.mod_eq_zero_of_dvd hm0
      unfold M at h0'
      omega
    by_cases h3 : q = 3
    · subst q
      have := Nat.mod_eq_zero_of_dvd hqs
      have := (s_mod_three s h0 hs (d-2)).2
      omega
    omega
  have he : q = M n := by
    apply rigid hn hn' hq1 hqm
    have he := Nat.pow_dvd_pow 2 (show A ≤ d-2+2 by omega)
    exact (hl hq hq3 hqs).imp (Nat.dvd_trans he) (Nat.dvd_trans he)
  have ht := (hit_prime n).mpr (he ▸ hq)
  rw [hfalse] at ht
  contradiction

include h0 hs hl in
theorem miss_coprime_Q {A n : Nat} {ds : List Nat}
    (ha : 3 ≤ A) (hn : A ≤ n) (hn' : n < 2*A)
    (hd : ∀ d ∈ ds, A ≤ d) (hfalse : hit n = false) : (M n).Coprime (Q s ds) := by
  induction ds with
  | nil => exact Nat.coprime_one_right _
  | cons d ds ih =>
    rw [Q]
    apply Nat.Coprime.mul_right
    · exact miss_coprime s h0 hs hl ha hn hn' (hd d (by simp)) hfalse
    · exact ih (fun j hj => hd j (by simp [hj]))

theorem split_R (ps : List Nat) :
    R ps = R (ps.filter fun p => !hit p) * R (ps.filter hit) := by
  induction ps with
  | nil => simp [R]
  | cons p ps ih =>
    cases h : hit p <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, R, ih] <;> ac_rfl

include h0 hs hl in
theorem nonhits_coprime {A : Nat} {ps : List Nat}
    (ha : 3 ≤ A) (hp : ∀ n ∈ ps, A ≤ n ∧ n < 2*A) :
    (R (ps.filter fun p => !hit p)).Coprime (Q s ps) := by
  suffices h : ∀ xs : List Nat, (∀ n ∈ xs, n ∈ ps ∧ hit n = false) →
      (R xs).Coprime (Q s ps) by
    apply h
    simp [List.mem_filter]
  intro xs hx
  induction xs with
  | nil => exact Nat.coprime_one_left _
  | cons p xs ih =>
    rw [R]
    obtain ⟨hmem,hf⟩ := hx p (by simp)
    obtain ⟨hn,hn'⟩ := hp p hmem
    exact (miss_coprime_Q s h0 hs hl ha hn hn' (fun d hd => (hp d hd).1) hf).mul_left
      (ih (fun n hn => hx n (by simp [hn])))

include hr in
theorem hits_dvd {ps : List Nat} (hp : ∀ n ∈ ps, 2 < n) :
    R (ps.filter hit) ∣ Q s ps := by
  induction ps with
  | nil => exact Nat.dvd_refl _
  | cons n ps ih =>
    have ht := ih (fun d hd => hp d (by simp [hd]))
    rw [Q, List.filter_cons]
    split
    · rename_i h
      rw [R]
      exact Nat.mul_dvd_mul (hr (hp n (by simp)) ((hit_prime n).mp h)) ht
    · exact Nat.dvd_mul_left_of_dvd ht _

include h0 hs hl hr in
theorem gcd_eq {A : Nat} {ps : List Nat} (ha : 3 ≤ A)
    (hp : ∀ n ∈ ps, A ≤ n ∧ n < 2*A) :
    Nat.gcd (R ps) (Q s ps) = R (ps.filter hit) := by
  rw [split_R ps, (nonhits_coprime s h0 hs hl ha hp).gcd_mul_left_cancel]
  have h := hits_dvd s hr (ps := ps) (fun n hn => by have := (hp n hn).1; omega)
  exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.dvd_refl _) h)

include h0 hs hl hr in
theorem gcd_interval {A B : Nat} (ha : 3 ≤ A) (hb : B < 2*A) :
    Nat.gcd (R (List.range' A (B+1-A))) (Q s (List.range' A (B+1-A))) =
    R ((List.range' A (B+1-A)).filter hit) := by
  apply gcd_eq s h0 hs hl hr ha
  intro n hn
  simp only [List.mem_range', Nat.one_mul] at hn
  obtain ⟨k,hk,rfl⟩ := hn
  omega

include h0 hs hl hr in
theorem gcd_dyadic {i : Nat} (hi : 2 ≤ i) :
    Nat.gcd (R (List.range' (2^i) (2^i))) (Q s (List.range' (2^i) (2^i))) =
    R ((List.range' (2^i) (2^i)).filter hit) := by
  have ha : 3 ≤ 2^i := Nat.le_trans (by decide : 3 ≤ 4) (Nat.pow_le_pow_right (n:=2) (by decide) hi)
  apply gcd_eq s h0 hs hl hr ha
  intro n hn
  simp only [List.mem_range', Nat.one_mul] at hn
  obtain ⟨k,hk,rfl⟩ := hn
  omega

#print axioms isPrime_iff
#print axioms hit_prime
#print axioms has_prime
#print axioms rigid
#print axioms s_mod_three
#print axioms miss_coprime
#print axioms miss_coprime_Q
#print axioms nonhits_coprime
#print axioms hits_dvd
#print axioms gcd_eq
#print axioms gcd_interval
#print axioms gcd_dyadic

end Batch
