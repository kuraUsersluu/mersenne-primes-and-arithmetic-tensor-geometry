import BinaryBasisColumns
import BinaryBasisRoots
import BinaryNineteenRoot

/-!
# Common binary inputs in degree nineteen

The input list multiplies the eight entries of Pullagurla, Table 2,
row (8,19) over the binary field, by the common scalar a^6 + a^7.
The proof checks the resulting power sums and decoder directly.
-/

namespace BinarySubrank

open Module Polynomial

private def support19 (i : Fin 8) : List ℕ :=
  [[6, 7], [3, 5, 8, 13], [0, 2, 8, 11, 15, 17],
   [3, 7, 8, 13], [4, 6, 9, 14], [1, 3, 9, 12, 16, 18],
   [4, 8, 9, 14], [4, 5, 9, 10, 11, 12, 13]][i.val]?.getD []

private def table19 (k : Fin 8) (n : ℕ) : ZMod 2 :=
  if ([183, 165, 22, 211, 248, 78, 186, 228, 157, 18, 131, 209, 136, 208, 137, 209, 216, 233,
       204, 74, 218, 217, 248, 30, 147, 18, 227, 220, 201, 11, 81, 56, 68, 202, 58, 36, 151][n]?.getD 0 :
       ℕ).testBit k.val then 1 else 0

private theorem bound19 : ∀ i, ∀ n ∈ support19 i, n ≤ 18 := by
  have h : ∀ i, (support19 i).all (fun n => decide (n ≤ 18)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

set_option maxHeartbeats 1500000 in
private theorem recurrence19 : ∀ (k : Fin 8) (j : Fin 18),
    table19 k (5+j.val) + table19 k (2+j.val) + table19 k (1+j.val) + table19 k j.val =
    table19 k (19+j.val) := by decide

set_option maxHeartbeats 4000000 in
private theorem products19 : ∀ i j k : Fin 8,
    pairSum (table19 k) (support19 i) (support19 j) =
    if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

private theorem root19 (hd : finrank (ZMod 2) L = 19) :
    ∃ a : L, a ^ 19 = a ^ 5 + a ^ 2 + a + 1 := by
  let f : L[X] := X ^ 19 + (X ^ 5 + X ^ 2 + X + 1)
  have hdeg : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    intro he
    have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 19 by rw [he]; decide)
    have hcoeff : f.coeff 19 = (1 : L) := by
      simp [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    rw [hcoeff] at hz
    exact one_ne_zero hz
  have hr : ∀ (E : Type) [Field E] [Algebra L E] [CharP E 2] (a : E),
      aeval a f = 0 → a ^ (2 ^ 19) = a := by
    intro E _ _ _ a ha
    have h : a ^ 19 + (a ^ 5 + a ^ 2 + a + 1) = 0 := by
      simpa [f] using ha
    exact (frobenius_nineteen (CharTwo.add_eq_zero.mp h)).1
  obtain ⟨a, ha⟩ := exists_frobenius_root hd f hdeg hr
  refine ⟨a, CharTwo.add_eq_zero.mp ?_⟩
  simpa [f] using ha

theorem degree_nineteen_common (hd : finrank (ZMod 2) L = 19) :
    ∃ (x : Fin 8 → L) (D : Fin 8 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha⟩ := root19 hd
  obtain ⟨D, hD⟩ := prescribe_frobenius hd (frobenius_nineteen ha).2 (by decide) table19
  have ha' : a ^ 19 = a ^ 5 + a ^ 2 + a ^ 1 + 1 := by rw [pow_one, ha]
  have hall := read_four_terms (N := 36) ha' (by decide) (by decide) (by decide) hD recurrence19
  exact common_of_table (b := 18) a support19 table19 D hall bound19 products19

#print axioms degree_nineteen_common

end BinarySubrank
