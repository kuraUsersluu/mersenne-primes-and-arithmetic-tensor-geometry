import BinaryBasisColumns
import BinaryFourteenRoot

/-!
# Six common input columns in a binary extension of degree fourteen

On y^2 + y = x(x+1)/(x^3+x+1) take x = a + 1 and
y = a^12 + a^7 + a^6 + a^5 + a^4 + a^3 + a.
The six columns are a^2 times the pairwise products of the entries
of (x+1, x, x^2+x) and (y, y+1). We check them directly.
-/

namespace BinarySubrank

open Module

private def support14 (i : Fin 6) : List ℕ :=
  match i.val with
  | 0 => [1, 2, 7, 8, 9, 10]
  | 1 => [1, 2, 3, 7, 8, 9, 10]
  | 2 => [0, 2, 6, 10]
  | 3 => [0, 3, 6, 10]
  | 4 => [1, 3, 7, 11]
  | _ => [1, 4, 7, 11]

private def table14 (k : Fin 6) (n : ℕ) : ZMod 2 :=
  if ([60, 10, 34, 0, 15, 3, 3, 3, 51, 25, 57, 52, 26, 26,
       53, 36, 34, 63, 22, 10, 45, 19, 4][n]?.getD 0 : ℕ).testBit k.val
  then 1 else 0

private theorem bound14 : ∀ i, ∀ n ∈ support14 i, n ≤ 11 := by
  have h : ∀ i, (support14 i).all (fun n => decide (n ≤ 11)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

private theorem recurrence14 : ∀ (k : Fin 6) (j : Fin 9),
    table14 k (5+j.val) + table14 k (3+j.val) + table14 k (1+j.val) + table14 k j.val =
    table14 k (14+j.val) := by decide

set_option maxHeartbeats 1600000 in
private theorem products14 : ∀ i j k : Fin 6,
    pairSum (table14 k) (support14 i) (support14 j) =
    if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

-- Since 2^14 - 1 = 43 * 381, a^381 ≠ 1 forces 43 to divide the order.
omit [CharP L 2] in
private theorem prescribe14 (hd : finrank (ZMod 2) L = 14) {a : L}
    (hn : (a ^ (2 ^ 7)) ^ 3 ≠ a ^ 3) :
    ∃ D : Fin 6 → L →ₗ[ZMod 2] ZMod 2, ∀ k i, i < 14 → D k (a ^ i) = table14 k i := by
  have ha : a ≠ 0 := by
    intro h
    apply hn
    simp [h]
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  letI : Fintype L := Fintype.ofFinite L
  have hdiv : orderOf a ∣ 43 * 381 := by
    have h := FiniteField.pow_card_sub_one_eq_one a ha
    rw [← FiniteField.pow_finrank_eq_card 2 L, hd] at h
    exact orderOf_dvd_of_pow_eq_one h
  have h43 : 43 ∣ orderOf a := by
    by_contra h
    have hp : Nat.Prime 43 := by decide
    have hc : Nat.Coprime (orderOf a) 43 := (hp.coprime_iff_not_dvd.mpr h).symm
    have hz : a ^ 381 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left hdiv)
    apply hn
    rw [← pow_mul, show (2 : ℕ) ^ 7 * 3 = 381 + 3 from rfl, pow_add, hz, one_mul]
  have hmin : ∀ i : Fin 14, 0 < i.val → ¬ 43 ∣ 2 ^ i.val - 1 := by decide
  exact prescribe_powers hd (a := a) rfl (Nat.pos_of_dvd_of_pos hdiv (by decide)).ne'
    (fun i hi ht => hmin i hi (h43.trans ht)) table14

/-- The same six elements serve in both input slots in degree fourteen. -/
theorem degree_fourteen_common (hd : finrank (ZMod 2) L = 14) :
    ∃ (x : Fin 6 → L) (D : Fin 6 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨a, ha, hn⟩ := root_fourteen hd
  obtain ⟨D, hD⟩ := prescribe14 hd hn
  have ha' : a ^ 14 = a ^ 5 + a ^ 3 + a ^ 1 + 1 := by rw [pow_one, ha]
  exact common_of_table (b := 11) a support14 table14 D
    (read_four_terms (N := 22) ha' (by decide) (by decide) (by decide) hD recurrence14)
    bound14 products14

#print axioms degree_fourteen_common

end BinarySubrank
