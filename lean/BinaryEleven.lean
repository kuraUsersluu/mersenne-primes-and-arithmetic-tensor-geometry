import BinaryBasisColumns
import BinaryElevenRoot

/-!
# Five common input columns in a binary extension of degree eleven

On y^2 + y = x^3 + x take x = a + 1, y = a^7 + a^6 + a^3 + a^2 + a.
Evaluating x+y+(y+1)/x, 1+x, 1+y, 1+x+y, x+x^2 gives the five columns
below. We check their products directly in the power basis.
-/

namespace BinarySubrank

open Module

private def support11 (i : Fin 5) : List ℕ :=
  match i.val with
  | 0 => [3, 7]
  | 1 => [1]
  | 2 => [0, 1, 2, 3, 6, 7]
  | 3 => [2, 3, 6, 7]
  | _ => [1, 2]

private def table11 (k : Fin 5) (n : ℕ) : ZMod 2 :=
  if ([14, 2, 2, 2, 18, 25, 10, 2, 18, 25, 0,
       28, 27, 24, 11][n]?.getD 0 : ℕ).testBit k.val
  then 1 else 0

private theorem bound11 : ∀ i, ∀ n ∈ support11 i, n ≤ 7 := by
  have h : ∀ i, (support11 i).all (fun n => decide (n ≤ 7)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

private theorem recurrence11 : ∀ (k : Fin 5) (j : Fin 4),
    table11 k (4+j.val) + table11 k (2+j.val) + table11 k (1+j.val) + table11 k j.val =
    table11 k (11+j.val) := by decide

set_option maxHeartbeats 1600000 in
private theorem products11 : ∀ i j k : Fin 5,
    pairSum (table11 k) (support11 i) (support11 j) =
    if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

/-- The same five elements serve in both input slots in degree eleven. -/
theorem degree_eleven_common (hd : finrank (ZMod 2) L = 11) :
    ∃ (x : Fin 5 → L) (D : Fin 5 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha, hn⟩ := root_eleven hd
  obtain ⟨D, hD⟩ := prescribe_frobenius (m := 1) hd hn (by decide) table11
  have ha' : a ^ 11 = a ^ 4 + a ^ 2 + a ^ 1 + 1 := by rw [pow_one, ha]
  exact common_of_table (b := 7) a support11 table11 D
    (read_four_terms (N := 14) ha' (by decide) (by decide) (by decide) hD recurrence11)
    bound11 products11

#print axioms degree_eleven_common

end BinarySubrank
