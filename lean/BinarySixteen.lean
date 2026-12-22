import BinaryBasisColumns
import BinaryBasisRoots
import BinarySixteenRoot

/-!
# Seven common input columns in a binary extension of degree sixteen

The seven columns are obtained from Pullagurla, Table 2, row (7,16) over
the binary field, by raising each entry to the 32nd power and multiplying
it by a^6 + a^12. We check the transformed columns directly.
-/

namespace BinarySubrank

open Module Polynomial

-- Exponents of the nonzero terms in each column.
private def support16 (i : Fin 7) : List ℕ :=
  [[6, 12], [4, 8, 9, 10, 13], [1, 15], [0, 3, 4, 6, 12, 15],
   [0, 6, 7, 8], [0, 4, 8, 10, 12, 14], [7, 11, 13]][i.val]?.getD []

-- Bit k of entry n is the value of the k-th output functional on a^n.
private def table16 (k : Fin 7) (n : ℕ) : ZMod 2 :=
  if ([13, 33, 51, 118, 113, 98, 66, 35, 113, 86, 0, 103, 105, 126, 94, 11,
       42, 100, 3, 39, 70, 48, 2, 28, 104, 6, 28, 109, 88, 92, 55][n]?.getD 0 :
       ℕ).testBit k.val then 1 else 0

private theorem bound16 : ∀ i, ∀ n ∈ support16 i, n ≤ 15 := by
  have h : ∀ i, (support16 i).all (fun n => decide (n ≤ 15)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

set_option maxHeartbeats 1200000 in
private theorem recurrence16 : ∀ (k : Fin 7) (j : Fin 15),
    table16 k (5+j.val) + table16 k (3+j.val) + table16 k (2+j.val) + table16 k j.val =
    table16 k (16+j.val) := by decide

set_option maxHeartbeats 2000000 in
private theorem products16 : ∀ i j k : Fin 7,
    pairSum (table16 k) (support16 i) (support16 j) =
    if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

private theorem root16 (hd : finrank (ZMod 2) L = 16) :
    ∃ a : L, a ^ 16 = a ^ 5 + a ^ 3 + a ^ 2 + 1 := by
  let f : L[X] := X ^ 16 + (X ^ 5 + X ^ 3 + X ^ 2 + 1)
  have hdeg : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    intro he
    have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 16 by rw [he]; decide)
    have hcoeff : f.coeff 16 = (1 : L) := by
      simp [f, coeff_add, coeff_X_pow, coeff_one]
    rw [hcoeff] at hz
    exact one_ne_zero hz
  have hr : ∀ (E : Type) [Field E] [Algebra L E] [CharP E 2] (a : E),
      aeval a f = 0 → a ^ (2 ^ 16) = a := by
    intro E _ _ _ a ha
    have h : a ^ 16 + (a ^ 5 + a ^ 3 + a ^ 2 + 1) = 0 := by
      simpa [f] using ha
    exact (frobenius_sixteen (CharTwo.add_eq_zero.mp h)).1
  obtain ⟨a, ha⟩ := exists_frobenius_root hd f hdeg hr
  refine ⟨a, CharTwo.add_eq_zero.mp ?_⟩
  simpa [f] using ha

/-- The same seven elements serve in both input slots in degree sixteen. -/
theorem degree_sixteen_common (hd : finrank (ZMod 2) L = 16) :
    ∃ (x : Fin 7 → L) (D : Fin 7 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha⟩ := root16 hd
  obtain ⟨D, hD⟩ := prescribe_frobenius hd (frobenius_sixteen ha).2 (by decide) table16
  have hall := read_four_terms (N := 30) ha (by decide) (by decide) (by decide) hD recurrence16
  exact common_of_table (b := 15) a support16 table16 D hall bound16 products16

#print axioms degree_sixteen_common

end BinarySubrank
