import BinaryWitnessBasis

/-!
# A root of a binary polynomial of degree sixteen

Squaring modulo X^16 + X^5 + X^3 + X^2 + 1 gives X after sixteen iterations.
After eight iterations the difference from X is coprime to the polynomial.
-/

namespace BinarySubrank

variable {E : Type} [Field E] [CharP E 2] {a : E}

set_option maxHeartbeats 800000

private theorem square4 (a : E) :
    (a ^ 5 + a ^ 3 + a ^ 2 + 1) ^ 2 =
      a ^ 10 + a ^ 6 + a ^ 4 + 1 := by
  grind

private theorem square5 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 10 + a ^ 6 + a ^ 4 + 1) ^ 2 =
      a ^ 12 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + 1 := by
  grind

private theorem square6 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 12 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + 1) ^ 2 =
      a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 7 + a ^ 4 + a ^ 3 := by
  grind

private theorem square7 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 7 + a ^ 4 + a ^ 3) ^ 2 =
      a ^ 8 + a ^ 7 + a ^ 3 + a := by
  grind

private theorem square8 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 8 + a ^ 7 + a ^ 3 + a) ^ 2 =
      a ^ 14 + a ^ 6 + a ^ 5 + a ^ 3 + 1 := by
  grind

private theorem square9 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 14 + a ^ 6 + a ^ 5 + a ^ 3 + 1) ^ 2 =
      a ^ 15 + a ^ 14 + a ^ 10 + a ^ 4 + a ^ 3 + a + 1 := by
  grind

private theorem square10 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 14 + a ^ 10 + a ^ 4 + a ^ 3 + a + 1) ^ 2 =
      a ^ 15 + a ^ 12 + a ^ 9 + a ^ 7 + a ^ 6 + a ^ 4 := by
  grind

private theorem square11 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 12 + a ^ 9 + a ^ 7 + a ^ 6 + a ^ 4) ^ 2 =
      a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 5 + a ^ 3 + a + 1 := by
  grind

private theorem square12 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 5 + a ^ 3 + a + 1) ^ 2 =
      a ^ 15 + a ^ 14 + a ^ 12 + a ^ 10 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 := by
  grind

private theorem square13 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 14 + a ^ 12 + a ^ 10 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3) ^ 2 =
      a ^ 15 + a ^ 14 + a ^ 13 + a ^ 11 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2 + 1 := by
  grind

private theorem square14 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 14 + a ^ 13 + a ^ 11 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2 + 1) ^ 2 =
      a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 3 + a ^ 2 + 1 := by
  grind

private theorem square15 (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 3 + a ^ 2 + 1) ^ 2 =
      a := by
  grind

private theorem coprime16 (a : E) :
    (a ^ 8 + a ^ 7 + a ^ 3) * (a ^ 14 + a ^ 12 + a ^ 10 + a ^ 8 + a ^ 5 + a ^ 4 + a ^ 3) +
      (a ^ 16 + (a ^ 5 + a ^ 3 + a ^ 2 + 1)) * (a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + 1) = 1 := by
  grind

omit [CharP E 2] in
private theorem next_square {r s : E} {j : ℕ}
    (h : a ^ (2 ^ j) = r) (hs : r ^ 2 = s) : a ^ (2 ^ (j + 1)) = s := by
  rw [pow_succ, pow_mul, h, hs]

/-- A root is fixed by the sixteenth Frobenius iterate but not the eighth. -/
theorem frobenius_sixteen (ha : a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    a ^ (2 ^ 16) = a ∧ a ^ (2 ^ 8) ≠ a := by
  have hf : a ^ 16 + (a ^ 5 + a ^ 3 + a ^ 2 + 1) = 0 := CharTwo.add_eq_zero.mpr ha
  have h4 : a ^ (2 ^ 4) = a ^ 5 + a ^ 3 + a ^ 2 + 1 := ha
  have h5 := next_square h4 (square4 a)
  have h6 := next_square h5 (square5 ha)
  have h7 := next_square h6 (square6 ha)
  have h8 := next_square h7 (square7 ha)
  have h9 := next_square h8 (square8 ha)
  have h10 := next_square h9 (square9 ha)
  have h11 := next_square h10 (square10 ha)
  have h12 := next_square h11 (square11 ha)
  have h13 := next_square h12 (square12 ha)
  have h14 := next_square h13 (square13 ha)
  have h15 := next_square h14 (square14 ha)
  have h16 := next_square h15 (square15 ha)
  refine ⟨h16, ?_⟩
  intro he
  have hz : a ^ 8 + a ^ 7 + a ^ 3 = 0 :=
    add_right_cancel ((h8.symm.trans he).trans (zero_add a).symm)
  have hc := coprime16 a
  rw [hz, hf, zero_mul, zero_mul, add_zero] at hc
  exact zero_ne_one hc

#print axioms frobenius_sixteen

end BinarySubrank
