import BinaryWitnessBasis

/-!
# Five labels in a binary extension of degree ten

An element of order 11 gives a basis on the first ten powers. The eleventh
power in the cyclic list is determined by the vanishing geometric sum.
The two input lists are identical. Only the 5 by 5 products of these
columns enter the finite calculation.
-/

namespace BinarySubrank

open Module Finset

private def exponents10 (i : Fin 5) : List ℕ :=
  match i.val with
  | 0 => [1, 2, 5]
  | 1 => [3]
  | 2 => [0, 1, 3, 4, 8]
  | 3 => [0, 1, 6]
  | _ => [2, 3, 4]

-- The bits in one entry give all five evaluations of a power.
private def table10 (k : Fin 5) (i : ℕ) : ZMod 2 :=
  if ([19, 0, 27, 15, 14, 18, 2, 16, 28, 1, 20][i % 11]?.getD 0 : ℕ).testBit k.val
  then 1 else 0

private def pairSum (w : ℕ → ZMod 2) (s t : List ℕ) : ZMod 2 :=
  (s.map fun i => (t.map fun j => w (i+j)).sum).sum

private theorem last10 : ∀ k : Fin 5, ∑ i ∈ range 10, table10 k i = table10 k 10 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  decide

set_option maxHeartbeats 800000 in
private theorem products10 : ∀ i j k : Fin 5,
    pairSum (table10 k) (exponents10 i) (exponents10 j) =
      if i = j ∧ j = k then 1 else 0 := by
  decide

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

private def column10 (a : L) (s : List ℕ) : L :=
  (s.map fun i => a ^ i).sum

omit [CharP L 2] [FiniteDimensional (ZMod 2) L] in
private theorem read_product (D : L →ₗ[ZMod 2] ZMod 2) (a : L) (w : ℕ → ZMod 2)
    (h : ∀ n, D (a ^ n) = w n) (s t : List ℕ) :
    D (column10 a s * column10 a t) = pairSum w s t := by
  unfold column10 pairSum
  rw [← List.sum_map_mul_right, map_list_sum]
  simp only [List.map_map, Function.comp_def, ← List.sum_map_mul_left,
    map_list_sum, ← pow_add, h]

private theorem read_powers10 (hd : finrank (ZMod 2) L = 10) {a : L}
    (ho : orderOf a = 11) :
    ∃ D : Fin 5 → L →ₗ[ZMod 2] ZMod 2, ∀ k n, D k (a ^ n) = table10 k n := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨D, hD⟩ := prescribe_powers hd ho (by decide) (by decide) table10
  have hg : ∑ i ∈ range 11, a ^ i = 0 := by
    obtain ⟨hp, hn⟩ := orderOf_eq_prime_iff.mp ho
    have h := geom_sum_mul a 11
    rw [hp, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
  rw [sum_range_succ] at hg
  have hlast (k : Fin 5) : D k (a ^ 10) = table10 k 10 := by
    rw [← CharTwo.add_eq_zero.mp hg, map_sum]
    refine Eq.trans ?_ (last10 k)
    exact Finset.sum_congr rfl fun i hi => hD k i (mem_range.mp hi)
  refine ⟨D, ?_⟩
  intro k n
  have hper : table10 k (n % 11) = table10 k n := by
    simp only [table10, Nat.mod_mod]
  rw [← pow_mod_orderOf a n, ho, ← hper]
  have h : n % 11 < 11 := Nat.mod_lt n (by decide)
  rcases lt_or_eq_of_le (show n % 11 ≤ 10 by omega) with h' | h'
  · exact hD k _ h'
  · rw [h']
    exact hlast k

/-- A common input list and five linear output functionals in degree ten. -/
theorem degree_ten_common (hd : finrank (ZMod 2) L = 10) :
    ∃ (x : Fin 5 → L) (D : Fin 5 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  have hcard : 11 ∣ Nat.card Lˣ := by
    rw [Nat.card_units, ← FiniteField.pow_finrank_eq_natCard 2 L, hd]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 11 hcard
  have ho : orderOf (u : L) = 11 := by rw [orderOf_units, hu]
  obtain ⟨D, hD⟩ := read_powers10 hd ho
  refine ⟨fun i => column10 (u : L) (exponents10 i), D, ?_⟩
  intro i j k
  rw [read_product (D k) (u : L) (table10 k) (hD k)]
  exact products10 i j k

#print axioms degree_ten_common

end BinarySubrank
