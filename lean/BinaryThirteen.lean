import BinaryBasisColumns
import BinaryThirteenRoot

/-!
# Six common inputs in a binary extension of degree thirteen

The input masks 1, 1654, 6528, 1357, 5440, 2714 are the degree-thirteen
binary entry of Pullagurla's Table 2. The low bit is the constant term.
The output table gives all six bits on powers of the root up to degree 24.
-/

namespace BinarySubrank

open Module

private def exponents13 (i : Fin 6) : List ℕ :=
  match i.val with
  | 0 => [0]
  | 1 => [1, 2, 4, 5, 6, 9, 10]
  | 2 => [7, 8, 11, 12]
  | 3 => [0, 2, 3, 6, 8, 10]
  | 4 => [6, 8, 10, 12]
  | _ => [1, 3, 4, 7, 9, 11]

private def table13 (k : Fin 6) (n : ℕ) : ZMod 2 :=
  if ([1, 27, 57, 46, 50, 23, 29, 62, 18, 3, 25, 58, 22,
       6, 7, 29, 63, 9, 27, 57, 15, 61, 10, 34, 54][n]?.getD 0 : ℕ).testBit k.val
  then 1 else 0

private theorem bound13 : ∀ i, ∀ n ∈ exponents13 i, n ≤ 12 := by
  have h : ∀ i, (exponents13 i).all (fun n => decide (n ≤ 12)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

private theorem recurrence13 : ∀ (k : Fin 6) (j : Fin 12),
    table13 k (4+j.val) + table13 k (3+j.val) + table13 k (1+j.val) + table13 k j.val =
    table13 k (13+j.val) := by
  decide

set_option maxHeartbeats 2200000 in
private theorem products13 : ∀ i j k : Fin 6,
    pairSum (table13 k) (exponents13 i) (exponents13 j) =
      if i = j ∧ j = k then 1 else 0 := by
  decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

/-- A common input list and six linear output functionals in degree thirteen. -/
theorem degree_thirteen_common (hd : finrank (ZMod 2) L = 13) :
    ∃ (x : Fin 6 → L) (D : Fin 6 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha, hn⟩ := root_thirteen hd
  obtain ⟨D, hD⟩ := prescribe_frobenius (m := 1) hd hn (by decide) table13
  have ha' : a ^ 13 = a ^ 4 + a ^ 3 + a ^ 1 + 1 := by rw [pow_one, ha]
  exact common_of_table (b := 12) a exponents13 table13 D
    (read_four_terms (N := 24) ha' (by decide) (by decide) (by decide) hD recurrence13)
    bound13 products13

#print axioms degree_thirteen_common

end BinarySubrank
