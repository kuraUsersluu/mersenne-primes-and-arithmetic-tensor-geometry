import OddEquality
import MultProductComponents
import Mathlib.Algebra.Algebra.Pi

/-!
# Projecting a diagonal with unit inputs to a field

For a commutative algebra of dimension 2r - 1 and a diagonal of size r
with unit inputs, every field quotient has a single generator. The
ground field has at least r - 1 elements. For products of fields the
unit hypotheses mean that each input is nonzero on every component.
-/

open Finset Module

namespace OddMultiplication

/-- Normalize a diagonal of arbitrary finite index type, then pass to a
field quotient. Distinctness of the points is proved before projection. -/
theorem unit_quotient {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [FiniteDimensional K R] [Field L] [Algebra K L]
    {J : Type} [Fintype J] [DecidableEq J]
    {x y : J → R} {D : J → R →ₗ[K] K}
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (hd : finrank K R + 1 = 2 * Fintype.card J)
    (hx : ∀ j, IsUnit (x j)) (hy : ∀ j, IsUnit (y j))
    (f : R →ₐ[K] L) (hf : Function.Surjective f) :
    (∃ θ : L, IntermediateField.adjoin K ({θ} : Set L) = ⊤) ∧
      Nonempty (Fin (Fintype.card J - 1) ↪ K) := by
  let n := Fintype.card J - 1
  let e : Option (Fin n) ≃ J := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, Fintype.card_fin]
    unfold n
    omega)
  have he (i j k : Option (Fin n)) :
      D (e k) (x (e i) * y (e j)) = if i = j ∧ j = k then 1 else 0 := by
    simpa only [e.injective.eq_iff] using h (e i) (e j) (e k)
  obtain ⟨B,hB⟩ := normalize_units
    (x := x ∘ e) (y := y ∘ e) (D := D ∘ e) he (fun i => hx (e i)) (hy (e none))
  exact B.necessary_projection (by unfold n; omega) hB f hf

#print axioms unit_quotient

end OddMultiplication

namespace MultProduct

open TraceSubrank

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  {φ : ∀ i, L i →ₗ[K] K} {A : Finset ι}

private theorem unit_of_support (K : Type) [Field K] [∀ i, Algebra K (L i)]
    (w : ∀ i, L i) (hw : ∀ i ∈ A, w i ≠ 0) : IsUnit (project K L A w) := by
  apply IsUnit.of_mul_eq_one (fun i : A => (w i)⁻¹)
  funext i
  exact mul_inv_cancel₀ (hw i i.property)

/-- A diagonal at the odd-dimensional bound with all input columns
supported on A forces each field in A to be simple. The field K has
enough elements for all but one of the projective interpolation points. -/
theorem unit_projection [∀ i, FiniteDimensional K (L i)]
    {J : Type} [Fintype J] [DecidableEq J] {x y z : J → ∀ i, L i} {o : ι}
    (h : MultProduct.Diagonal K L φ A x y z) (ho : o ∈ A)
    (hd : (∑ i ∈ A, finrank K (L i)) + 1 = 2 * Fintype.card J)
    (hx : ∀ j, ∀ i ∈ A, x j i ≠ 0) (hy : ∀ j, ∀ i ∈ A, y j i ≠ 0) :
    (∃ θ : L o, IntermediateField.adjoin K ({θ} : Set (L o)) = ⊤) ∧
      Nonempty (Fin (Fintype.card J - 1) ↪ K) := by
  let D : J → (∀ i : A, L i) →ₗ[K] K := fun k =>
    pairing K L φ A (fun _ => 1) (project K L A (z k))
  have he (i j k) : D k (project K L A (x i) * project K L A (y j)) =
      if i = j ∧ j = k then 1 else 0 := by
    rw [← h i j k, ← pairing_project]
    change (∑ s : A, φ s (1 * z k s * (x i s * y j s))) =
      ∑ s : A, φ s (x i s * y j s * z k s)
    exact sum_congr rfl fun s _ => by rw [one_mul, mul_comm]
  have hdim : finrank K (∀ i : A, L i) + 1 = 2 * Fintype.card J := by
    rw [Module.finrank_pi_fintype, sum_coe_sort A (fun i => finrank K (L i)), hd]
  let t : A := ⟨o,ho⟩
  exact OddMultiplication.unit_quotient
    (x := project K L A ∘ x) (y := project K L A ∘ y) (D := D) he hdim
    (fun j => unit_of_support K (x j) (hx j)) (fun j => unit_of_support K (y j) (hy j))
    (Pi.evalAlgHom K (fun i : A => L i) t)
    (Function.surjective_eval (β := fun i : A => L i) t)

#print axioms unit_projection

end MultProduct
