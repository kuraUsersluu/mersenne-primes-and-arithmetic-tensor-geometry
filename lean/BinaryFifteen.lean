import BinaryBasisColumns
import BinaryFifteenRoot

/-!
# Six common inputs in a binary extension of degree fifteen

The input masks 298, 263, 460, 506, 596, 526 have degree at most nine.
Their products require four output values beyond the power basis.
-/

namespace BinarySubrank

open Module

private def exponents15 (i : Fin 6) : List ℕ :=
  match i.val with
  | 0 => [1, 3, 5, 8]
  | 1 => [0, 1, 2, 8]
  | 2 => [2, 3, 6, 7, 8]
  | 3 => [1, 3, 4, 5, 6, 7, 8]
  | 4 => [2, 4, 6, 9]
  | _ => [1, 2, 3, 9]

private def table15 (k : Fin 6) (n : ℕ) : ZMod 2 :=
  if ([0, 0, 42, 13, 22, 25, 37, 59, 0, 58, 48, 34, 63, 14, 54,
       60, 62, 20, 57][n]?.getD 0 : ℕ).testBit k.val
  then 1 else 0

private theorem bound15 : ∀ i, ∀ n ∈ exponents15 i, n ≤ 9 := by
  have h : ∀ i, (exponents15 i).all (fun n => decide (n ≤ 9)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

private theorem recurrence15 : ∀ (k : Fin 6) (j : Fin 4),
    table15 k (4+j.val) + table15 k (2+j.val) + table15 k (1+j.val) + table15 k j.val =
    table15 k (15+j.val) := by
  decide

set_option maxHeartbeats 2200000 in
private theorem products15 : ∀ i j k : Fin 6,
    pairSum (table15 k) (exponents15 i) (exponents15 j) =
      if i = j ∧ j = k then 1 else 0 := by
  decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

/-- A common input list and six linear output functionals in degree fifteen. -/
theorem degree_fifteen_common (hd : finrank (ZMod 2) L = 15) :
    ∃ (x : Fin 6 → L) (D : Fin 6 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha, hn, hmin⟩ := root_fifteen hd
  obtain ⟨D, hD⟩ := prescribe_powers hd (a := a) rfl hn hmin table15
  have ha' : a ^ 15 = a ^ 4 + a ^ 2 + a ^ 1 + 1 := by rw [pow_one, ha]
  exact common_of_table (b := 9) a exponents15 table15 D
    (read_four_terms (N := 18) ha' (by decide) (by decide) (by decide) hD recurrence15)
    bound15 products15

#print axioms degree_fifteen_common

end BinarySubrank
