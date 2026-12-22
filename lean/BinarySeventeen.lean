import BinaryBasisColumns
import BinaryBasisRoots
import BinarySeventeenRoot

/-!
# Common binary inputs in degree seventeen

Evaluate seven cubics at (2,10020,1) on the binary plane quartic,
raise to the eighth power and multiply by 6457 in the power basis.
The proof checks the resulting power sums and decoder directly.
-/

namespace BinarySubrank

open Module Polynomial

private def support17 (i : Fin 7) : List ℕ :=
  [[3, 8, 9, 10, 14, 15, 16], [3, 5, 6, 7, 8, 12, 15], [4, 5, 10, 13, 15, 16],
   [1, 6, 10], [4, 8, 15, 16], [6, 12, 13, 14],
   [3, 5, 6, 8, 15]][i.val]?.getD []

private def table17 (k : Fin 7) (n : ℕ) : ZMod 2 :=
  if ([0, 43, 92, 76, 114, 83, 1, 105, 97, 122, 109, 2, 43, 77, 23, 94, 66, 67,
       20, 20, 127, 96, 54, 24, 85, 67, 68, 85, 26, 33, 69, 2, 118][n]?.getD 0 :
       ℕ).testBit k.val then 1 else 0

private theorem bound17 : ∀ i, ∀ n ∈ support17 i, n ≤ 16 := by
  have h : ∀ i, (support17 i).all (fun n => decide (n ≤ 16)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

set_option maxHeartbeats 1500000 in
private theorem recurrence17 : ∀ (k : Fin 7) (j : Fin 16),
    table17 k (5+j.val) + table17 k (3+j.val) + table17 k (2+j.val) + table17 k j.val =
    table17 k (17+j.val) := by decide

set_option maxHeartbeats 4000000 in
private theorem products17 : ∀ i j k : Fin 7,
    pairSum (table17 k) (support17 i) (support17 j) =
    if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

private theorem root17 (hd : finrank (ZMod 2) L = 17) :
    ∃ a : L, a ^ 17 = a ^ 5 + a ^ 3 + a ^ 2 + 1 := by
  let f : L[X] := X ^ 17 + (X ^ 5 + X ^ 3 + X ^ 2 + 1)
  have hdeg : f.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    intro he
    have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 17 by rw [he]; decide)
    have hcoeff : f.coeff 17 = (1 : L) := by
      simp [f, coeff_add, coeff_X_pow, coeff_one]
    rw [hcoeff] at hz
    exact one_ne_zero hz
  have hr : ∀ (E : Type) [Field E] [Algebra L E] [CharP E 2] (a : E),
      aeval a f = 0 → a ^ (2 ^ 17) = a := by
    intro E _ _ _ a ha
    have h : a ^ 17 + (a ^ 5 + a ^ 3 + a ^ 2 + 1) = 0 := by
      simpa [f] using ha
    exact (frobenius_seventeen (CharTwo.add_eq_zero.mp h)).1
  obtain ⟨a, ha⟩ := exists_frobenius_root hd f hdeg hr
  refine ⟨a, CharTwo.add_eq_zero.mp ?_⟩
  simpa [f] using ha

theorem degree_seventeen_common (hd : finrank (ZMod 2) L = 17) :
    ∃ (x : Fin 7 → L) (D : Fin 7 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha⟩ := root17 hd
  obtain ⟨D, hD⟩ := prescribe_frobenius hd (frobenius_seventeen ha).2 (by decide) table17
  have hall := read_four_terms (N := 32) ha (by decide) (by decide) (by decide) hD recurrence17
  exact common_of_table (b := 16) a support17 table17 D hall bound17 products17

#print axioms degree_seventeen_common

end BinarySubrank
