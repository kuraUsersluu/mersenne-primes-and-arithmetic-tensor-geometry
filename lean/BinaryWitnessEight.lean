import BinaryWitnessBasis

/-!
# Four labels in a binary extension of degree eight

The factor X^8 + X^5 + X^4 + X^3 + 1 of X^17 - 1 has a root a of
order 17. Both inputs use the four elements 1, a, a^4, a^5.
-/

namespace BinarySubrank

open Module Polynomial

private theorem factor_seventeen {R : Type} [CommRing R] [CharP R 2] (z : R) :
    (z ^ 8 + (z ^ 5 + z ^ 4 + z ^ 3 + 1)) *
    (z ^ 9 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + 1) = z ^ 17 - 1 := by
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 + 2 by norm_num, CharTwo.add_self_eq_zero]
  rw [CharTwo.sub_eq_add]
  ring_nf
  simp only [CharTwo.two_eq_zero, h4, mul_zero, add_zero]

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

set_option maxRecDepth 100000 in
private theorem root_eight (hd : finrank (ZMod 2) L = 8) :
    ∃ a : L, orderOf a = 17 ∧ a ^ 8 = a ^ 5 + a ^ 4 + a ^ 3 + 1 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  have hc : Nat.card L = 256 := by
    rw [← FiniteField.pow_finrank_eq_natCard 2 L, hd]
    rfl
  have hs : Splits (X ^ 256 - X : L[X]) := by
    rw [← hc]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  let f : L[X] := X ^ 8 + (X ^ 5 + X ^ 4 + X ^ 3 + 1)
  have hf : f ∣ X ^ 17 - 1 :=
    ⟨X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1, (factor_seventeen (X : L[X])).symm⟩
  have hg : (X ^ 17 - 1 : L[X]) ∣ X ^ 256 - X := by
    have h : (X ^ 17 - 1 : L[X]) ∣ X ^ 255 - 1 :=
      set_option maxRecDepth 10000 in
        dvd_pow_sub_one_of_dvd (r := X) (a := 17) (b := 255) (by norm_num)
    rw [show (X ^ 256 - X : L[X]) = (X ^ 255 - 1) * X by
      rw [sub_mul, one_mul, ← pow_succ]]
    exact dvd_mul_of_dvd_left h X
  have hsf : Splits f := hs.of_dvd
    (FiniteField.X_pow_card_sub_X_ne_zero L (by decide : 1 < 256)) (hf.trans hg)
  have hdeg : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    intro he
    have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 8 by rw [he]; decide)
    have hcoeff : f.coeff 8 = (1 : L) := by
      simp [f, coeff_add, coeff_X_pow, coeff_one]
    rw [hcoeff] at hz
    exact one_ne_zero hz
  obtain ⟨a, ha⟩ := hsf.exists_eval_eq_zero hdeg
  have ha' : a ^ 8 + (a ^ 5 + a ^ 4 + a ^ 3 + 1) = 0 := by
    simpa [f] using ha
  refine ⟨a, orderOf_eq_prime ?_ ?_, CharTwo.add_eq_zero.mp ha'⟩
  · apply sub_eq_zero.mp
    rw [← factor_seventeen, ha', zero_mul]
  · intro h
    rw [h] at ha'
    norm_num at ha'
    exact ((CharP.cast_eq_zero_iff L 2 5).not.mpr (by decide)) ha'

private def exponent8 (i : Fin 4) : ℕ :=
  [0, 1, 4, 5][i.val]?.getD 0

-- The k-th bit of the entry at index i is the k-th output on a^i.
private def table8 (k : Fin 4) (i : ℕ) : ZMod 2 :=
  if ([1, 0, 2, 5, 0, 0, 0, 10, 4, 0, 8][i]?.getD 0 : ℕ).testBit k.val then 1 else 0

private theorem recurrence8 : ∀ k j, j < 3 →
    table8 k (5 + j) + table8 k (4 + j) + table8 k (3 + j) + table8 k j =
    table8 k (8 + j) := by
  have h : ∀ (k : Fin 4) (j : Fin 3),
      table8 k (5 + j.val) + table8 k (4 + j.val) + table8 k (3 + j.val) + table8 k j.val =
      table8 k (8 + j.val) := by decide
  exact fun k j hj => h k ⟨j, hj⟩

private theorem products8 : ∀ i j k : Fin 4,
    table8 k (exponent8 i + exponent8 j) = if i = j ∧ j = k then 1 else 0 := by
  decide

/-- A common input list and four linear output functionals in degree eight. -/
theorem degree_eight_common (hd : finrank (ZMod 2) L = 8) :
    ∃ (x : Fin 4 → L) (D : Fin 4 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ho, ha⟩ := root_eight hd
  obtain ⟨D, hD⟩ := prescribe_powers hd ho (by decide) (by decide) table8
  have hmore (k : Fin 4) (j : ℕ) (hj : j < 3) :
      D k (a ^ (8 + j)) = table8 k (8 + j) := by
    rw [pow_add, ha, add_mul, add_mul, add_mul, one_mul,
      ← pow_add, ← pow_add, ← pow_add, map_add, map_add, map_add,
      hD k (5+j) (by omega), hD k (4+j) (by omega), hD k (3+j) (by omega),
      hD k j (by omega)]
    exact recurrence8 k j hj
  have hall (k : Fin 4) (n : ℕ) (hn : n ≤ 10) :
      D k (a ^ n) = table8 k n := by
    by_cases h : n < 8
    · exact hD k n h
    · simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using hmore k (n-8) (by omega)
  have hbound : ∀ i, exponent8 i ≤ 5 := by decide
  refine ⟨fun i => a ^ exponent8 i, D, ?_⟩
  intro i j k
  rw [← pow_add, hall k _ (Nat.add_le_add (hbound i) (hbound j))]
  exact products8 i j k

#print axioms degree_eight_common

end BinarySubrank


