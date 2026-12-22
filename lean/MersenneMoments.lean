import Batch
import MomentPrecision

/-!
The link between power sums and the Mersenne count.
The list of distinct prime divisors is constructed by trial division.
The power sums use the actual value 2^(ω(M_d)-1) at each input d.
-/

namespace MersenneMoments
open Zhou PrimeArithmetic PowerMoments

def primeDivisors (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun q => isPrime q && decide (q ∣ n))

theorem mem_primeDivisors {n q : Nat} (hn : 0 < n) :
    q ∈ primeDivisors n ↔ Prime q ∧ q ∣ n := by
  simp only [primeDivisors, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Batch.isPrime_iff, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2), h⟩⟩

theorem primeDivisors_of_prime {n : Nat} (hp : Prime n) : primeDivisors n = [n] := by
  have empty : (List.range n).filter (fun q => isPrime q && decide (q ∣ n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq h
    simp only [Bool.and_eq_true, Batch.isPrime_iff, decide_eq_true_eq] at h
    have := h.1.1
    rw [List.mem_range] at hq
    rcases hp.2 _ h.2 with he | he <;> omega
  rw [primeDivisors, List.range_succ, List.filter_append, empty]
  simp [Batch.isPrime_iff, hp]

private theorem power_of_unique (n q : Nat) (hn : 0 < n)
    (hu : ∀ p, Prime p → p ∣ n → p = q) : ∃ e : Nat, n = q^e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · exact ⟨0, h⟩
    obtain ⟨p,hp,hd⟩ := Batch.has_prime n (by omega)
    have he := hu p hp hd
    subst p
    obtain ⟨a,ha⟩ := hd
    have ha0 : 0 < a := by
      cases a with
      | zero => simp at ha; omega
      | succ => omega
    have halt : a < n := by
      rw [ha]
      simpa using Nat.mul_lt_mul_of_pos_right hp.1 ha0
    obtain ⟨e,he⟩ := ih a halt ha0 (fun p hq hd => hu p hq
      (Nat.dvd_trans hd (by rw [ha]; exact Nat.dvd_mul_left _ _)))
    exact ⟨e+1, by rw [ha, he, Nat.pow_succ']⟩

/-- For odd q and odd exponent, (q^e+1)/(q+1) is an odd integer. -/
private theorem odd_quotient (q t : Nat) (hq : q = 2*t+1) (k : Nat) :
    ∃ c : Nat, q^(2*k+1) + 1 = (q+1) * (2*c+1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨q^2*c + q*t, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.pow_add]
    have he := congrArg (fun x : Nat => x*q^2) hc
    grind

private theorem nonsquare (x : Nat) : x^2 % 8 ≠ 7 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  have all : ∀ i : Fin 8, i.val^2 % 8 ≠ 7 := by decide
  exact all ⟨x%8,h⟩

theorem no_proper_power {d q e : Nat} (hd : 3 ≤ d) (hq : 1 < q)
    (h : M d = q^e) : e = 1 := by
  have h8 : 8 ∣ 2^d := Nat.pow_dvd_pow 2 hd
  have he := Nat.mod_eq_zero_of_dvd h8
  have hp := Nat.two_pow_pos d
  unfold M at h
  have hm : q^e % 8 = 7 := by omega
  by_cases h2 : e % 2 = 0
  · have hs : (q^(e/2))^2 % 8 = 7 := by
      rw [← Nat.pow_mul, show e/2*2=e by omega, hm]
    exact (nonsquare _ hs).elim
  have he1 : 1 ≤ e := by omega
  have hdq : q ∣ q^e := by simpa using Nat.pow_dvd_pow q he1
  have hodd : q = 2*(q/2)+1 := by
    by_cases hq2 : 2 ∣ q
    · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hq2 hdq)
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at hq2
    omega
  obtain ⟨c,hc⟩ := odd_quotient q _ hodd (e/2)
  rw [show 2*(e/2)+1=e by omega] at hc
  have hc2 : Nat.Coprime 2 (2*c+1) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show (2*c+1)%2=1 by omega, Nat.gcd_one_left]
  have hdiv : 2*c+1 ∣ 2^d := ⟨q+1, by rw [Nat.mul_comm]; omega⟩
  have hu := (hc2.symm.pow_right d).eq_one_of_dvd hdiv
  rw [hu, Nat.mul_one] at hc
  by_cases h1 : 1 < e
  · have := Nat.pow_lt_pow_right hq h1
    rw [Nat.pow_one] at this
    omega
  omega

theorem exponent_zero {d : Nat} (hd : 3 ≤ d) :
    (primeDivisors (M d)).length - 1 = 0 ↔ hit d = true := by
  rw [Batch.hit_prime]
  change _ ↔ Prime (M d)
  constructor
  · intro h
    have hn : 1 < M d := by
      have : 8 ≤ 2^d := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
      unfold M; omega
    have hn0 : 0 < M d := by omega
    obtain ⟨q,hq,hdiv⟩ := Batch.has_prime _ hn
    have hm := (mem_primeDivisors hn0).mpr ⟨hq,hdiv⟩
    have hl := List.length_pos_of_mem hm
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp
      (show (primeDivisors (M d)).length = 1 by omega)
    have hu : ∀ a, Prime a → a ∣ M d → a = q := by
      intro a ha had
      have ma := (mem_primeDivisors hn0).mpr ⟨ha,had⟩
      simp only [hp, List.mem_singleton] at ma hm
      exact ma.trans hm.symm
    obtain ⟨e,he⟩ := power_of_unique _ _ hn0 hu
    rw [no_proper_power hd hq.1 he, Nat.pow_one] at he
    rwa [he]
  · intro h
    rw [primeDivisors_of_prime h]
    rfl

theorem factor_exponent {p d : Nat} (h1 : 1 < d) (hlt : d < p) (hd : d ∣ p) :
    M d ∣ M p ∧ 2 ≤ M d ∧ M d < M p := by
  have hpow : 4 ≤ 2^d := Nat.pow_le_pow_right (show 0 < 2 by decide) h1
  have hl := Nat.pow_lt_pow_right (show 1 < 2 by decide) hlt
  have hmod : 2^d % M d = 1 := by
    rw [Nat.mod_eq_sub_mod (show 2^d ≥ M d by unfold M; omega)]
    rw [show 2^d-M d = 1 by unfold M; omega, Nat.mod_eq_of_lt (by unfold M; omega)]
  have hm : 2^p % M d = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, Nat.pow_mul, Nat.pow_mod, hmod, Nat.one_pow, Nat.mod_eq_of_lt (by unfold M; omega)]
  have h := Nat.dvd_sub_mod (n := M d) (2^p)
  rw [hm] at h
  exact ⟨h, by unfold M; omega, by unfold M; omega⟩

theorem prime_exponent {d : Nat} (hd : 3 ≤ d) (hh : hit d = true) : isPrime d = true := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by omega, ?_⟩
  intro e he he2 hdiv
  obtain ⟨hdv,hl,hu⟩ := factor_exponent he2 he hdiv
  exact ((hit_iff d).mp hh).2 _ hu hl hdv

def entries (ds : List Nat) : List (Nat × Nat) :=
  ds.map (fun d => ((primeDivisors (M d)).length - 1, 1))

theorem cardinality (ds : List Nat) : moment (entries ds) 0 = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [entries, moment] at *; omega

theorem count_ones (ds : List Nat) (hd : ∀ d ∈ ds, 3 ≤ d) :
    ones (entries ds) = ds.countP hit := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hi := ih (fun a ha => hd a (by simp [ha]))
    have h := exponent_zero (hd d (by simp))
    unfold entries at *
    rw [List.map_cons, ones, hi, List.countP_cons]
    simp [h, Nat.add_comm]

def candidates (j : Nat) := (block j).filter isPrime

theorem on_candidates (j : Nat) : ones (entries (candidates j)) = count j := by
  have hl : ∀ d ∈ block j, 3 ≤ d := by
    intro d hd
    have h2 : 2 ≤ Y j := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.two_pow_pos j)
    have := ((mem_block _ _).mp hd).1
    omega
  unfold candidates count
  rw [count_ones _ (fun d hd => hl d (List.mem_filter.mp hd).1)]
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro d hd
  cases hh : hit d with
  | false => simp
  | true => simp [prime_exponent (hl d hd) hh]

/-- The only numerical input here is an upper bound on the number of
prime exponents in the interval. CandidateBound proves it without a sieve. -/
theorem fourth (bound : (candidates 4).length < 2^28) :
    count 4 = 31 ↔ combine (shifts 7) (moment (entries (candidates 4))) 0 %
      2^28 = 161422277 := by
  rw [← on_candidates 4]
  exact seven _ (by rw [cardinality]; exact bound)

/-- Conditional solely on the size bound and the stated precisions
of supplied power sums, reduced values give the same count test. -/
theorem fourth_residues (bound : (candidates 4).length < 2^28) (C : Nat → Nat)
    (supplied : ∀ i, 1 ≤ i → i ≤ 7 →
      C i % 2^precision 7 i = moment (entries (candidates 4)) i % 2^precision 7 i) :
    count 4 = 31 ↔ combine (shifts 7) C 0 % 2^28 = 161422277 := by
  have hh : ∀ i, i ≤ 7 →
      C i % 2^precision 7 i = moment (entries (candidates 4)) i % 2^precision 7 i := by
    intro i hi
    by_cases h : i = 0
    · subst i
      rw [show precision 7 0 = 0 by decide, Nat.pow_zero, Nat.mod_one, Nat.mod_one]
    exact supplied i (by omega) hi
  have he := combine_precision 7 hh
  rw [show triangle 7 = 28 by decide] at he
  rw [he]
  exact fourth bound

#print axioms fourth_residues
#print axioms mem_primeDivisors
#print axioms primeDivisors_of_prime
#print axioms no_proper_power
#print axioms exponent_zero
#print axioms factor_exponent
#print axioms prime_exponent
#print axioms cardinality
#print axioms count_ones
#print axioms on_candidates
#print axioms fourth

end MersenneMoments
