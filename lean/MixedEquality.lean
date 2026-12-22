import MixedParts

/-!
# Multiplication at the upper bound over an arbitrary field

All odd-degree factors separate, even when some even-degree factors
are present. Each odd-degree factor must be simple and contain enough
distinct affine points. The criterion for the product leaves only the
multiplication problem on its even factors.
-/

namespace MultProduct

open Finset Module TraceSubrank

variable {K : Type} [Field K] {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [Fintype J] [DecidableEq J]
  [∀ i, FiniteDimensional K (L i)] {n : ℕ}
  {A : Finset ι} {o : ι} {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}

theorem attained_iff_even :
    Attained K L A ↔ Attained K L (A.filter fun i => Even (finrank K (L i))) ∧
    ∀ i ∈ A, ∀ n : ℕ, finrank K (L i) = 2*n+1 →
      (∃ θ : L i, IntermediateField.adjoin K ({θ} : Set (L i)) = ⊤) ∧
      Nonempty (Fin n ↪ K) := by
  rw [attained_iff_parts]
  have he : (A.filter fun i => ¬Odd (finrank K (L i))) =
      A.filter fun i => Even (finrank K (L i)) := by
    ext i
    simp only [mem_filter,Nat.not_odd_iff_even]
  rw [he]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i hi m hd
    apply (OddMultiplication.equality hd).mp
    exact (attained_iff_entries (n := m) (by omega)).mp (h i hi ⟨m,hd⟩)
  · rintro h i hi ⟨m,hd⟩
    apply (attained_iff_entries (n := m) (by omega)).mpr
    exact (OddMultiplication.equality hd).mpr (h i hi m hd)

theorem Diagonal.odd_factor (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (ho : o ∈ A) (hd : finrank K (L o) = 2*n+1) :
    OddMultiplication.Attains K (L o) n := by
  have ha : Attained K L A := by
    let e := (Fintype.equivFinOfCardEq ht).symm
    apply (attained_iff_diagonal hφ).mpr
    refine ⟨x ∘ e,y ∘ e,z ∘ e,fun i j k => ?_⟩
    simpa using h (e i) (e j) (e k)
  exact (attained_iff_entries (n := n) (by omega)).mp (ha.parts.2 o ho ⟨n,hd⟩)

variable [Fintype ι] {D : J → Dual K (∀ i, L i)}

theorem output_odd_factor
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (ht : Fintype.card J = ∑ i, (finrank K (L i) + 1) / 2)
    (hd : finrank K (L o) = 2*n+1) :
    OddMultiplication.Attains K (L o) n := by
  obtain ⟨φ,hφ⟩ := exists_nonzero K L
  obtain ⟨z,_,he⟩ := multiplication φ hφ h
  exact he.odd_factor (fun i _ => hφ i) ht (mem_univ o) hd

theorem output_odd_necessary
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (ht : Fintype.card J = ∑ i, (finrank K (L i) + 1) / 2)
    (hd : finrank K (L o) = 2*n+1) :
    (∃ θ : L o, IntermediateField.adjoin K ({θ} : Set (L o)) = ⊤) ∧
      Nonempty (Fin n ↪ K) :=
  (OddMultiplication.equality hd).mp (output_odd_factor h ht hd)

#print axioms attained_iff_even
#print axioms Diagonal.odd_factor
#print axioms output_odd_factor
#print axioms output_odd_necessary

end MultProduct

