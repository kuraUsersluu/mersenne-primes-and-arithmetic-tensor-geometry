import OddUnits

/-!
# Diagonals in each factor when both input lists consist of units

Every factor has a power basis. Restrict the affine points obtained in
the whole product to the number required for that factor, and interpolate
in the factor itself. Its degree can be even or odd.
-/

namespace MultProduct

open Finset Module OddMultiplication

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
  {φ : ∀ i, L i →ₗ[K] K} {A : Finset ι}
  {J : Type} [Fintype J] [DecidableEq J] {x y z : J → ∀ i, L i} {o : ι}

theorem unit_factor (h : MultProduct.Diagonal K L φ A x y z) (ho : o ∈ A)
    (hd : (∑ i ∈ A, finrank K (L i)) + 1 = 2 * Fintype.card J)
    (hx : ∀ j, ∀ i ∈ A, x j i ≠ 0) (hy : ∀ j, ∀ i ∈ A, y j i ≠ 0)
    {n : ℕ} (hn : 2 * n < finrank K (L o)) : Attains K (L o) n := by
  obtain ⟨hs,⟨ξ⟩⟩ := unit_projection h ho hd hx hy
  obtain ⟨B⟩ := power_basis hs
  have hle : finrank K (L o) ≤ ∑ i ∈ A, finrank K (L i) :=
    Finset.single_le_sum (f := fun i => finrank K (L i)) (fun _ _ => Nat.zero_le _) ho
  have hcard : n ≤ Fintype.card J - 1 := by omega
  obtain ⟨u,D,hD⟩ := OddMultiplication.lower B hn ((Fin.castLEEmb hcard).trans ξ)
  exact ⟨u,u,D,hD⟩

#print axioms unit_factor

end MultProduct
