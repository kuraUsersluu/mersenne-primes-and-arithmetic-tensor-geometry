import BinaryBasisRoots

/-!
# A root of the degree-thirteen polynomial in Pullagurla's Table 2

Successive squaring modulo X^13 + X^4 + X^3 + X + 1 gives X again
after thirteen iterations. Neither element of the prime field is a root.
-/

namespace BinarySubrank

open Module Polynomial

variable {E : Type} [Field E] [CharP E 2] {a : E}

set_option maxHeartbeats 800000

private theorem square3 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 8) ^ 2 =
      a ^ 7 + a ^ 6 + a ^ 4 + a ^ 3 := by
  grind

private theorem square4 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 7 + a ^ 6 + a ^ 4 + a ^ 3) ^ 2 =
      a ^ 12 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 + a := by
  grind

private theorem square5 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 12 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 + a) ^ 2 =
      a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 4 + a ^ 2 + a := by
  grind

private theorem square6 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 4 + a ^ 2 + a) ^ 2 =
      a ^ 12 + a ^ 11 + a ^ 9 + a ^ 6 + a ^ 5 + 1 := by
  grind

private theorem square7 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 12 + a ^ 11 + a ^ 9 + a ^ 6 + a ^ 5 + 1) ^ 2 =
      a ^ 12 + a ^ 11 + a ^ 8 + a ^ 5 := by
  grind

private theorem square8 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 12 + a ^ 11 + a ^ 8 + a ^ 5) ^ 2 =
      a ^ 11 + a ^ 9 + a ^ 7 + a ^ 4 + a ^ 3 + 1 := by
  grind

private theorem square9 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 11 + a ^ 9 + a ^ 7 + a ^ 4 + a ^ 3 + 1) ^ 2 =
      a ^ 12 + a ^ 10 + a ^ 3 + a ^ 2 := by
  grind

private theorem square10 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 12 + a ^ 10 + a ^ 3 + a ^ 2) ^ 2 =
      a ^ 12 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 3 + a := by
  grind

private theorem square11 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 12 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 3 + a) ^ 2 =
      a ^ 12 + a ^ 10 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 4 := by
  grind

private theorem square12 (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    (a ^ 12 + a ^ 10 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 4) ^ 2 =
      a := by
  grind

omit [CharP E 2] in
private theorem next_square {r s : E} {j : ℕ}
    (h : a ^ (2 ^ j) = r) (hs : r ^ 2 = s) : a ^ (2 ^ (j + 1)) = s := by
  rw [pow_succ, pow_mul, h, hs]

private theorem frobenius_thirteen (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    a ^ (2 ^ 13) = a := by
  have h3 : a ^ (2 ^ 3) = a ^ 8 := rfl
  have h4 := next_square h3 (square3 ha)
  have h5 := next_square h4 (square4 ha)
  have h6 := next_square h5 (square5 ha)
  have h7 := next_square h6 (square6 ha)
  have h8 := next_square h7 (square7 ha)
  have h9 := next_square h8 (square8 ha)
  have h10 := next_square h9 (square9 ha)
  have h11 := next_square h10 (square10 ha)
  have h12 := next_square h11 (square11 ha)
  have h13 := next_square h12 (square12 ha)
  exact h13

private theorem outside_prime_field (ha : a ^ 13 = a ^ 4 + a ^ 3 + a + 1) :
    a ^ 2 ≠ a := by
  grind

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

theorem root_thirteen (hd : finrank (ZMod 2) L = 13) :
    ∃ a : L, a ^ 13 = a ^ 4 + a ^ 3 + a + 1 ∧ a ^ 2 ≠ a := by
  let f : L[X] := X ^ 13 + (X ^ 4 + X ^ 3 + X + 1)
  have hf : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    intro he
    have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 13 by rw [he]; decide)
    have hcoeff : f.coeff 13 = (1 : L) := by
      simp [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    rw [hcoeff] at hz
    exact one_ne_zero hz
  obtain ⟨a, ha⟩ := exists_frobenius_root hd f hf (by
    intro E _ _ _ b hb
    apply frobenius_thirteen
    apply CharTwo.add_eq_zero.mp
    simpa [f] using hb)
  have ha' : a ^ 13 = a ^ 4 + a ^ 3 + a + 1 :=
    CharTwo.add_eq_zero.mp (by simpa [f] using ha)
  exact ⟨a, ha', outside_prime_field ha'⟩

#print axioms root_thirteen

end BinarySubrank
