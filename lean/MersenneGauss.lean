import PrimeArithmetic

/-!
Gauss's lemma for the multiplier 3 when q = 12 k + 7, followed by
the two Euler congruences for a prime Mersenne number. Lean 4.29.1, Std.
-/
namespace PrimeArithmetic
namespace Gauss

/-- Index of the absolute least residue of 3*(i+1), counted from zero. -/
private def rep (k i : Nat) : Nat :=
  if i < 2*k+1 then 3*(i+1)-1
  else if i < 4*k+2 then 12*k+7 - 3*(i+1) - 1
  else 3*(i+1) - (12*k+7) - 1

private theorem permProduct (k : Nat) :
    shiftedProduct ((List.range (6*k+3)).map (rep k)) =
    shiftedProduct (List.range (6*k+3)) := by
  apply productsEqual
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro i j hi hj hij he
    rw [List.mem_range] at hi hj
    unfold rep at he
    split at he <;> split at he <;> try omega
    all_goals split at he <;> try omega
    all_goals split at he <;> omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi ⊢
    unfold rep
    split <;> try omega
    split <;> omega
  · exact List.length_map _

/-- Sign bit of 3*(i+1), and the accumulated number of negative signs. -/
private def bit (k i : Nat) : Nat :=
  if i < 2*k+1 then 0 else if i < 4*k+2 then 1 else 0

private def flips (k n : Nat) : Nat := (n-(2*k+1)) - (n-(4*k+2))

private theorem step (k n : Nat) : flips k (n+1) = flips k n + bit k n := by
  unfold flips bit
  split <;> try omega
  split <;> omega

private theorem signRep {q k i : Nat} (hm : q = 12*k+7) :
    (3*(i+1)) % q = ((q-1)^(bit k i)*(rep k i+1)) % q := by
  unfold bit rep
  by_cases h : i < 2*k+1
  · simp only [if_pos h, Nat.pow_zero, Nat.one_mul]
    rw [show 3*(i+1)-1+1 = 3*(i+1) by omega]
  simp only [if_neg h]
  by_cases h' : i < 4*k+2
  · simp only [if_pos h', Nat.pow_one]
    rw [show 12*k+7-3*(i+1)-1+1 = q-3*(i+1) by omega]
    have he : (q-1)*(q-3*(i+1)) = q*(q-3*(i+1)-1)+3*(i+1) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub q (q-3*(i+1)) 1, Nat.mul_one]
      have hle := Nat.mul_le_mul_left q (show 1 ≤ q-3*(i+1) by omega)
      rw [Nat.mul_one] at hle
      omega
    rw [he, Nat.mul_add_mod_self_left]
  · simp only [if_neg h', Nat.pow_zero, Nat.one_mul]
    rw [show 3*(i+1)-(12*k+7)-1+1 = 3*(i+1)-q by omega]
    exact Nat.mod_eq_sub_mod (by omega)

private theorem prodLast (xs : List Nat) (a : Nat) :
    shiftedProduct (xs ++ [a]) = (a+1) * shiftedProduct xs := by
  simpa using productInsert xs [] a

private theorem exchange (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [Nat.mul_assoc a b, Nat.mul_left_comm b c, ← Nat.mul_assoc]

private theorem signProduct {q k : Nat} (hm : q = 12*k+7) (n : Nat) (hn : n ≤ 6*k+3) :
    3^n * shiftedProduct (List.range n) % q =
      (q-1)^(flips k n) * shiftedProduct ((List.range n).map (rep k)) % q := by
  induction n with
  | zero => simp [shiftedProduct, flips]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, prodLast, prodLast,
        step, Nat.pow_add (q-1), Nat.pow_succ]
    have he := modTimes (signRep (i := n) hm) (ih (by omega))
    rw [Nat.mul_comm (3^n) 3, exchange, he, exchange ((q-1)^bit k n),
        Nat.mul_comm ((q-1)^bit k n)]

private theorem negOneOdd {q : Nat} (hq : 1 < q) (k : Nat) :
    (q-1)^(2*k+1) % q = q-1 := by
  have hs : (q-1)^2 % q = 1 := by
    have he : (q-1)*(q-1) = q*(q-2)+1 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_two]
      have h := Nat.mul_le_mul_left q (show 2 ≤ q by omega)
      rw [Nat.mul_two] at h
      omega
    rw [Nat.pow_two, he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq]
  have he : ((q-1)^2)^k % q = 1 := by
    rw [Nat.pow_mod, hs, Nat.one_pow, Nat.mod_eq_of_lt hq]
  rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, he, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- For q = 12 k + 7 prime exactly 2k+1 of the triples have a negative
least absolute residue. The complete product is a unit modulo q. -/
theorem three {q k : Nat} (hq : Prime q) (hm : q = 12*k+7) :
    3^((q-1)/2) % q = q-1 := by
  have h := signProduct hm (6*k+3) (Nat.le_refl _)
  rw [permProduct, show flips k (6*k+3) = 2*k+1 by unfold flips; omega] at h
  have hu := productUnit hq (List.range (6*k+3)) (by
    intro i hi
    rw [List.mem_range] at hi
    omega)
  rw [show (q-1)/2 = 6*k+3 by omega, cancelMod hu h, negOneOdd hq.1]

end Gauss

private theorem fourMod (n : Nat) : 2^(2*n) % 3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, show 2^2 % 3 = 1 by decide, Nat.one_pow]

/-- A prime Mersenne number of exponent at least 4 has odd exponent. -/
theorem mersenneOdd {p q : Nat} (hp : 4 ≤ p) (hM : q = 2^p-1) (hq : Prime q) :
    p % 2 = 1 := by
  have hb := Nat.pow_le_pow_right (show 0 < 2 by decide) hp
  by_cases he : p % 2 = 0
  · have h : 2^p % 3 = 1 := by
      have heq : 2*(p/2) = p := by omega
      simpa only [heq] using fourMod (p/2)
    rcases hq.2 3 (by omega) with hx | hx <;> omega
  · omega

theorem mersenneThree {p q : Nat} (hp : 4 ≤ p) (hM : q = 2^p-1) (hq : Prime q) :
    3^((q-1)/2) % q = q-1 := by
  have hodd := mersenneOdd hp hM hq
  have h3 : 2^p % 3 = 2 := by
    have h : 2^p = 2^(2*(p/2))*2 := by
      rw [← Nat.pow_succ, show (2*(p/2)).succ = p by omega]
    rw [h, Nat.mul_mod, fourMod]
  have h4 : 2^p = 2^(p-2)*4 := by
    rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_add, show p-2+2 = p by omega]
  apply Gauss.three (k := q/12) hq
  omega

/-- For odd p the element 2^((p+1)/2) is a square root of 2 modulo M_p. -/
theorem mersenneTwo {p q : Nat} (hp : 4 ≤ p) (hM : q = 2^p-1) (hq : Prime q) :
    2^((q-1)/2) % q = 1 := by
  have hodd := mersenneOdd hp hM hq
  have hb := Nat.pow_le_pow_right (show 0 < 2 by decide) hp
  have he : 2^p = 2^(p-1)*2 := by
    rw [← Nat.pow_succ, show (p-1).succ = p by omega]
  have hq2 : 2 < q := by omega
  have h1 : 2^p % q = 1 := by
    rw [show 2^p = q+1 by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hq.1]
  have hx : (2^((p+1)/2))^2 % q = 2 := by
    rw [← Nat.pow_mul, show (p+1)/2*2 = p+1 by omega, Nat.pow_succ, Nat.mul_mod,
        h1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hq2]
  have hn : ¬q ∣ 2^((p+1)/2) := by
    intro hd
    rw [Nat.pow_two, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hd _)] at hx
    omega
  have hf := fermat hq hn
  rw [show q-1 = 2*((q-1)/2) by omega, Nat.pow_mul, Nat.pow_mod, hx] at hf
  exact hf

#print axioms Gauss.three
#print axioms mersenneOdd
#print axioms mersenneThree
#print axioms mersenneTwo
end PrimeArithmetic
