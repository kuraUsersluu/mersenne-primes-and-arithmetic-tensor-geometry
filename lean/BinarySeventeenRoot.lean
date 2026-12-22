import BinaryWitnessBasis

/-!
# A binary polynomial of degree seventeen

Successive squarings modulo X ^ 17 + X ^ 5 + X ^ 3 + X ^ 2 + 1 give X
after seventeen steps. Neither zero nor one is a root.
-/

namespace BinarySubrank

variable {E : Type} [Field E] [CharP E 2] {a : E}

set_option maxHeartbeats 800000

private theorem square4 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 16) ^ 2 =
      a ^ 15 + a ^ 8 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
  grind

private theorem square5 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 8 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) ^ 2 =
      a ^ 15 + a ^ 13 + a ^ 8 + a ^ 3 + a ^ 2 + a + 1 := by
  grind

private theorem square6 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 13 + a ^ 8 + a ^ 3 + a ^ 2 + a + 1) ^ 2 =
      a ^ 15 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 9 + a ^ 3 + a ^ 2 + a + 1 := by
  grind

private theorem square7 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 9 + a ^ 3 + a ^ 2 + a + 1) ^ 2 =
      a ^ 15 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 + 1 := by
  grind

private theorem square8 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 + 1) ^ 2 =
      a ^ 15 + a ^ 13 + a ^ 12 + a ^ 10 + a ^ 8 + a ^ 6 + a ^ 3 + a + 1 := by
  grind

private theorem square9 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 13 + a ^ 12 + a ^ 10 + a ^ 8 + a ^ 6 + a ^ 3 + a + 1) ^ 2 =
      a ^ 15 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 + a + 1 := by
  grind

private theorem square10 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 + a + 1) ^ 2 =
      a ^ 16 + a ^ 15 + a ^ 14 + a ^ 12 + a ^ 10 + a ^ 8 + a ^ 2 + a + 1 := by
  grind

private theorem square11 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 16 + a ^ 15 + a ^ 14 + a ^ 12 + a ^ 10 + a ^ 8 + a ^ 2 + a + 1) ^ 2 =
      a ^ 16 + a ^ 14 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 7 + a ^ 5 + a ^ 4 + a ^ 3 := by
  grind

private theorem square12 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 16 + a ^ 14 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 7 + a ^ 5 + a ^ 4 + a ^ 3) ^ 2 =
      a ^ 16 + a ^ 15 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 6 + a ^ 3 + a ^ 2 + 1 := by
  grind

private theorem square13 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 16 + a ^ 15 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 6 + a ^ 3 + a ^ 2 + 1) ^ 2 =
      a ^ 16 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 8 + a ^ 2 + a := by
  grind

private theorem square14 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 16 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 8 + a ^ 2 + a) ^ 2 =
      a ^ 15 + a ^ 13 + a ^ 5 + a ^ 3 + a + 1 := by
  grind

private theorem square15 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 15 + a ^ 13 + a ^ 5 + a ^ 3 + a + 1) ^ 2 =
      a ^ 16 + a ^ 15 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
  grind

private theorem square16 (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    (a ^ 16 + a ^ 15 + a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) ^ 2 =
      a := by
  grind

omit [CharP E 2] in
private theorem next_square {r s : E} {j : ℕ}
    (h : a ^ (2 ^ j) = r) (hs : r ^ 2 = s) : a ^ (2 ^ (j + 1)) = s := by
  rw [pow_succ, pow_mul, h, hs]

theorem frobenius_seventeen (ha : a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1) :
    a ^ (2 ^ 17) = a ∧ a ^ (2 ^ 1) ≠ a := by
  have h4 : a ^ (2 ^ 4) = a ^ 16 := rfl
  have h5 := next_square h4 (square4 ha)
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
  have h17 := next_square h16 (square16 ha)
  refine ⟨h17, ?_⟩
  intro he
  change a ^ 2 = a at he
  grind

#print axioms frobenius_seventeen

end BinarySubrank
