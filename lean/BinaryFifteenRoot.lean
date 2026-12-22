import BinaryBasisRoots

/-!
# A power basis in degree fifteen

Successive squaring modulo X^15 + X^4 + X^2 + X + 1 gives X after
fifteen iterations. To exclude the proper subfields it suffices to
check that neither the third nor the fifth iterate fixes the root.
-/

namespace BinarySubrank

open Module Polynomial

variable {E : Type} [Field E] [CharP E 2] {a : E}

set_option maxHeartbeats 800000

private theorem square3 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 8) ^ 2 =
      a ^ 5 + a ^ 3 + a ^ 2 + a := by
  grind

private theorem square4 (a : E) :
    (a ^ 5 + a ^ 3 + a ^ 2 + a) ^ 2 =
      a ^ 10 + a ^ 6 + a ^ 4 + a ^ 2 := by
  grind

private theorem square5 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 10 + a ^ 6 + a ^ 4 + a ^ 2) ^ 2 =
      a ^ 12 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 := by
  grind

private theorem square6 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 12 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4) ^ 2 =
      a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 4 + a ^ 2 + a := by
  grind

private theorem square7 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 14 + a ^ 13 + a ^ 12 + a ^ 11 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 4 + a ^ 2 + a) ^ 2 =
      a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 6 + a ^ 4 + a ^ 3 + a ^ 2 + a := by
  grind

private theorem square8 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 13 + a ^ 12 + a ^ 11 + a ^ 10 + a ^ 6 + a ^ 4 + a ^ 3 + a ^ 2 + a) ^ 2 =
      a ^ 11 + a ^ 10 + a ^ 9 + a ^ 5 + a + 1 := by
  grind

private theorem square9 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 11 + a ^ 10 + a ^ 9 + a ^ 5 + a + 1) ^ 2 =
      a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + a ^ 3 + a ^ 2 + 1 := by
  grind

private theorem square10 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + a ^ 3 + a ^ 2 + 1) ^ 2 =
      a ^ 14 + a ^ 12 + a ^ 11 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
  grind

private theorem square11 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 14 + a ^ 12 + a ^ 11 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) ^ 2 =
      a ^ 14 + a ^ 10 + a ^ 7 + a ^ 4 + a ^ 3 + a ^ 2 + a := by
  grind

private theorem square12 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 14 + a ^ 10 + a ^ 7 + a ^ 4 + a ^ 3 + a ^ 2 + a) ^ 2 =
      a ^ 13 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
  grind

private theorem square13 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 13 + a ^ 9 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) ^ 2 =
      a ^ 14 + a ^ 13 + a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2 := by
  grind

private theorem square14 (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    (a ^ 14 + a ^ 13 + a ^ 11 + a ^ 10 + a ^ 8 + a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2) ^ 2 =
      a := by
  grind

omit [CharP E 2] in
private theorem next_square {r s : E} {j : ℕ}
    (h : a ^ (2 ^ j) = r) (hs : r ^ 2 = s) : a ^ (2 ^ (j + 1)) = s := by
  rw [pow_succ, pow_mul, h, hs]

private theorem frobenius_fifteen (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    a ^ (2 ^ 15) = a := by
  have h3 : a ^ (2 ^ 3) = a ^ 8 := rfl
  have h4 := next_square h3 (square3 ha)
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
  exact h15

private theorem outside_eight (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    a ^ 8 ≠ a := by
  grind

private theorem outside_thirty_two (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    a ^ 32 ≠ a := by
  have h32 : a ^ 32 = a ^ 10 + a ^ 6 + a ^ 4 + a ^ 2 := by
    rw [show (32 : ℕ) = (8 * 2) * 2 by rfl, pow_mul, pow_mul, square3 ha, square4 a]
  rw [h32]
  grind

private theorem order_fifteen (ha : a ^ 15 = a ^ 4 + a ^ 2 + a + 1) :
    orderOf a ≠ 0 ∧ ∀ i : Fin 15, 0 < i.val → ¬ orderOf a ∣ 2 ^ i.val - 1 := by
  have hn : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have ho : orderOf a ∣ 2 ^ 15 - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ hn
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by decide), frobenius_fifteen ha]
  have hg : ∀ i : Fin 15, 0 < i.val →
      Nat.gcd (2 ^ 15 - 1) (2 ^ i.val - 1) ∣ 7 ∨
      Nat.gcd (2 ^ 15 - 1) (2 ^ i.val - 1) ∣ 31 := by decide
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, zero_dvd_iff] at ho
    exact (by decide : (2 : ℕ) ^ 15 - 1 ≠ 0) ho
  · intro i hi hdiv
    have h := Nat.dvd_gcd ho hdiv
    rcases hg i hi with h7 | h31
    · apply outside_eight ha
      rw [show (8 : ℕ) = 7+1 by rfl, pow_succ,
        orderOf_dvd_iff_pow_eq_one.mp (h.trans h7), one_mul]
    · apply outside_thirty_two ha
      rw [show (32 : ℕ) = 31+1 by rfl, pow_succ,
        orderOf_dvd_iff_pow_eq_one.mp (h.trans h31), one_mul]

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

theorem root_fifteen (hd : finrank (ZMod 2) L = 15) :
    ∃ a : L, a ^ 15 = a ^ 4 + a ^ 2 + a + 1 ∧
      orderOf a ≠ 0 ∧ ∀ i : Fin 15, 0 < i.val → ¬ orderOf a ∣ 2 ^ i.val - 1 := by
  let f : L[X] := X ^ 15 + (X ^ 4 + X ^ 2 + X + 1)
  have hf : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    intro he
    have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 15 by rw [he]; decide)
    have hcoeff : f.coeff 15 = (1 : L) := by
      simp [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    rw [hcoeff] at hz
    exact one_ne_zero hz
  obtain ⟨a, ha⟩ := exists_frobenius_root hd f hf (by
    intro E _ _ _ b hb
    apply frobenius_fifteen
    apply CharTwo.add_eq_zero.mp
    simpa [f] using hb)
  have ha' : a ^ 15 = a ^ 4 + a ^ 2 + a + 1 :=
    CharTwo.add_eq_zero.mp (by simpa [f] using ha)
  exact ⟨a, ha', order_fifteen ha'⟩

#print axioms root_fifteen

end BinarySubrank
