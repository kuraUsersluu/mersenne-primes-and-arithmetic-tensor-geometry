import BinaryBasisColumns

/-!
# Five common inputs in a binary extension of degree twelve

Let a have order thirteen. The columns are 1, a, a^5, a^4+a^5, a^5+a^6.
Only the last square needs the relation 1 + a + ... + a^12 = 0.
-/

namespace BinarySubrank

open Module Finset

private def exponents12 (i : Fin 5) : List ℕ :=
  match i.val with
  | 0 => [0]
  | 1 => [1]
  | 2 => [5]
  | 3 => [4, 5]
  | _ => [5, 6]

private def table12 (k : Fin 5) (n : ℕ) : ZMod 2 :=
  if ([1, 0, 2, 31, 0, 0, 0, 0, 12, 4, 4, 4, 20][n]?.getD 0 : ℕ).testBit k.val
  then 1 else 0

private theorem last12 : ∀ k : Fin 5, ∑ i ∈ range 12, table12 k i = table12 k 12 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  decide

private theorem bound12 : ∀ i, ∀ n ∈ exponents12 i, n ≤ 6 := by
  have h : ∀ i, (exponents12 i).all (fun n => decide (n ≤ 6)) = true := by decide
  exact fun i n hn => of_decide_eq_true (List.all_eq_true.mp (h i) n hn)

private theorem products12 : ∀ i j k : Fin 5,
    pairSum (table12 k) (exponents12 i) (exponents12 j) =
      if i = j ∧ j = k then 1 else 0 := by
  decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

/-- A common input list and five linear output functionals in degree twelve. -/
theorem degree_twelve_common (hd : finrank (ZMod 2) L = 12) :
    ∃ (x : Fin 5 → L) (D : Fin 5 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  have hcard : 13 ∣ Nat.card Lˣ := by
    rw [Nat.card_units, ← FiniteField.pow_finrank_eq_natCard 2 L, hd]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 13 hcard
  have ho : orderOf (u : L) = 13 := by rw [orderOf_units, hu]
  obtain ⟨D, hD⟩ := prescribe_powers hd ho (by decide) (by decide) table12
  have hg : ∑ i ∈ range 13, (u : L) ^ i = 0 := by
    obtain ⟨hp, hn⟩ := orderOf_eq_prime_iff.mp ho
    have h := geom_sum_mul (u : L) 13
    rw [hp, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
  rw [sum_range_succ] at hg
  refine common_of_table (b := 6) (u : L) exponents12 table12 D ?_ bound12 products12
  intro k n hn
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact hD k n hlt
  · change D k ((u : L) ^ 12) = table12 k 12
    rw [← CharTwo.add_eq_zero.mp hg, map_sum]
    refine Eq.trans ?_ (last12 k)
    exact Finset.sum_congr rfl fun i hi => hD k i (mem_range.mp hi)

#print axioms degree_twelve_common

end BinarySubrank
