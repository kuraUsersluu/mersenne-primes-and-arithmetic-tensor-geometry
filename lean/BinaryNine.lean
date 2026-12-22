import BinaryWitnessBasis

/-!
# Four common input columns in a binary extension of degree nine

The products of the four powers with exponents 0, 1, 3, 4 have degrees
at most eight. Each diagonal degree is absent from the mixed products.
-/

namespace BinarySubrank

open Module

private def exponent9 (i : Fin 4) : ℕ :=
  [0, 1, 3, 4][i.val]?.getD 0

private def table9 (k : Fin 4) (n : ℕ) : ZMod 2 :=
  if n = 2 * exponent9 k then 1 else 0

private theorem products9 : ∀ i j k : Fin 4,
    table9 k (exponent9 i + exponent9 j) = if i = j ∧ j = k then 1 else 0 := by decide

variable {L : Type} [Field L] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

/-- An element of order 73 gives the required power basis in degree nine. -/
theorem degree_nine_common (hd : finrank (ZMod 2) L = 9) :
    ∃ (x : Fin 4 → L) (D : Fin 4 → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  letI : Fact (Nat.Prime 73) := ⟨by decide⟩
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  have hcard : 73 ∣ Nat.card Lˣ := by
    rw [Nat.card_units, ← FiniteField.pow_finrank_eq_natCard 2 L, hd]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 73 hcard
  have ho : orderOf (u : L) = 73 := by rw [orderOf_units, hu]
  obtain ⟨D, hD⟩ := prescribe_powers hd ho (by decide) (by decide) table9
  have hb : ∀ i j, exponent9 i + exponent9 j < 9 := by decide
  refine ⟨fun i => (u : L) ^ exponent9 i, D, ?_⟩
  intro i j k
  rw [← pow_add, hD k _ (hb i j)]
  exact products9 i j k

#print axioms degree_nine_common

end BinarySubrank
