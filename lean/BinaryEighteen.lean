import BinaryBasisColumns

/-!
# Common binary inputs in degree eighteen

Evaluate seven cubics at (2,31013,1) on the binary plane quartic,
raise to the 256th power and multiply by 3823 in the power basis.
The proof checks the resulting power sums and decoder directly.
-/

namespace BinarySubrank

open Module Polynomial

private def support18 (i : Fin 7) : List ℕ :=
  [[1, 2, 3, 4, 11, 15, 17], [1, 2, 4, 7, 8, 15], [11, 12, 14, 15],
   [2, 15, 17], [4, 11, 15], [4, 15, 16, 17],
   [1, 2, 7, 12, 16, 17]][i.val]?.getD []

private def table18 (k : Fin 7) (n : ℕ) : ZMod 2 :=
  if ([123, 0, 44, 109, 0, 82, 88, 101, 122, 30, 108, 51, 27, 7, 53, 54, 12, 27,
       101, 108, 31, 118, 7, 103, 110, 105, 97, 123, 0, 44, 109, 0, 82, 88, 101][n]?.getD 0 :
       ℕ).testBit k.val then 1 else 0

private theorem bound18 : ∀ i, ∀ n ∈ support18 i, n ≤ 17 := by
  have h : ∀ i, (support18 i).all (fun n => decide (n ≤ 17)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

set_option maxHeartbeats 1500000 in
private theorem recurrence18 : ∀ (k : Fin 7) (j : Fin 17),
    table18 k (9+j.val) + table18 k (1+j.val) + table18 k (1+j.val) + table18 k j.val =
    table18 k (18+j.val) := by decide

set_option maxHeartbeats 4000000 in
private theorem products18 : ∀ i j k : Fin 7,
    pairSum (table18 k) (support18 i) (support18 j) =
    if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

theorem degree_eighteen_common (hd : finrank (ZMod 2) L = 18) :
    ∃ (x : Fin 7 → L) (D : Fin 7 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  let a := (g : L) ^ 9709
  have ho : orderOf a = 27 := by
    unfold a
    rw [orderOf_pow' _ (by decide : (9709 : ℕ) ≠ 0), orderOf_units, hg,
      Nat.card_units, ← FiniteField.pow_finrank_eq_natCard 2 L, hd]
    decide
  obtain ⟨D, hD⟩ := prescribe_powers hd ho (by decide) (by decide) table18
  have h9 : a ^ 9 ≠ 1 := by
    intro he
    have h := orderOf_dvd_of_pow_eq_one he
    rw [ho] at h
    exact (by decide : ¬27 ∣ 9) h
  have h27 : a ^ 27 = 1 := by rw [← ho, pow_orderOf_eq_one]
  have ha : a ^ 18 = a ^ 9 + a ^ 1 + a ^ 1 + 1 := by
    have hprod : (a ^ 18 + a ^ 9 + 1) * (a ^ 9 - 1) = 0 := by
      rw [show (a ^ 18 + a ^ 9 + 1) * (a ^ 9 - 1) = a ^ 27 - 1 by ring, h27, sub_self]
    have hz := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr h9)
    grind
  have hall := read_four_terms (N := 34) ha (by decide) (by decide) (by decide) hD recurrence18
  exact common_of_table (b := 17) a support18 table18 D hall bound18 products18

#print axioms degree_eighteen_common

end BinarySubrank
