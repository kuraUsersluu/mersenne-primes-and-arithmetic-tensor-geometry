import CoprimeFactors
import MersenneMoments

/-!
# Power sums of the actual numbers of factorizations

The argument works for a list with repetitions. It specializes to all the
prime exponents in a Zhou interval, prior to any divisor exclusions.
-/

namespace MersenneMoments

open Zhou PowerMoments

theorem primeDivisors_length {n : ℕ} (hn : n ≠ 0) :
    (primeDivisors n).length = n.primeFactors.card := by
  have hs : (primeDivisors n).toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, mem_primeDivisors (Nat.pos_of_ne_zero hn), Nat.mem_primeFactors,
      and_iff_left hn, Nat.prime_def]
    rfl
  have hnd : (primeDivisors n).Nodup := List.nodup_range.filter _
  rw [← hs, List.toFinset_card_of_nodup hnd]

private theorem large {d : ℕ} (hd : 3 ≤ d) : 1 < M d := by
  have : 8 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  unfold M
  omega

theorem factorizations {d : ℕ} (hd : 3 ≤ d) :
    (CoprimeFactors.unordered (M d)).card = 2 ^ ((primeDivisors (M d)).length - 1) := by
  rw [CoprimeFactors.unordered_card (large hd), primeDivisors_length (by have := large hd; omega)]

theorem one_factorization {d : ℕ} (hd : 3 ≤ d) :
    (CoprimeFactors.unordered (M d)).card = 1 ↔ (M d).Prime := by
  have hp : (M d).Prime ↔ hit d = true := by
    rw [Nat.prime_def]
    exact (Batch.hit_prime d).symm
  rw [factorizations hd, hp, ← exponent_zero hd]
  constructor
  · intro he
    by_contra h
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.pos_of_ne_zero h)
    omega
  · intro h
    rw [h, pow_zero]

theorem factor_sums (ds : List ℕ) (hd : ∀ d ∈ ds, 3 ≤ d) (k : ℕ) :
    moment (entries ds) k =
      (ds.map fun d => (CoprimeFactors.unordered (M d)).card ^ k).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have he := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    rw [show entries (d :: ds) = ((primeDivisors (M d)).length - 1, 1) :: entries ds from rfl,
      moment, one_mul, he, List.map_cons, List.sum_cons, factorizations (hd d (by simp))]

theorem candidate_factor_sums (j k : ℕ) :
    moment (entries (candidates j)) k =
      ((candidates j).map fun p => (CoprimeFactors.unordered (M p)).card ^ k).sum := by
  apply factor_sums
  intro d hd
  have h₂ : 2 ≤ Y j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos j)
  have := ((mem_block _ _).mp (List.mem_filter.mp hd).1).1
  omega

#print axioms primeDivisors_length
#print axioms factorizations
#print axioms one_factorization
#print axioms factor_sums
#print axioms candidate_factor_sums

end MersenneMoments
