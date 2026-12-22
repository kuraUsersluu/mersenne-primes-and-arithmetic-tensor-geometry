import MultProductDual
import MultProductOdd

/-!
# Diagonal restrictions of multiplication

An output functional meets a factor when it is nonzero on some element
supported on that factor. Both the bound and the description of equality
in odd degrees use only the original inputs and output functionals.
-/

namespace MultProduct

open Finset Module

variable (K : Type) [Field K] {ι : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

theorem exists_nonzero : ∃ φ : ∀ i, L i →ₗ[K] K, ∀ i, φ i ≠ 0 := by
  have hs (i : ι) : ∃ φ : L i →ₗ[K] K, φ ≠ 0 := by
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero K (one_ne_zero : (1 : L i) ≠ 0)
    exact ⟨φ, fun e => hφ (by rw [e, LinearMap.zero_apply])⟩
  exact Classical.axiomOfChoice hs

variable {K L} [Fintype ι] [∀ i, FiniteDimensional K (L i)]
  {J : Type} [Fintype J] [DecidableEq J]
  {x y : J → ∀ i, L i} {D : J → Dual K (∀ i, L i)}

/-- The diagonal size bound for multiplication over any field. -/
theorem output_upper
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) :
    Fintype.card J ≤ ∑ i, (finrank K (L i) + 1) / 2 := by
  obtain ⟨φ,hφ⟩ := exists_nonzero K L
  exact multiplication_upper φ hφ h

/-- In odd degrees equality assigns each triple to a unique common
factor. The original data on each fiber give a diagonal of the
maximum possible size for multiplication in that field. -/
theorem output_all_odd [DecidableEq ι]
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (ht : Fintype.card J = ∑ i, (finrank K (L i) + 1) / 2)
    (ho : ∀ i, Odd (finrank K (L i))) :
    ∃ f : J → ι,
      (∀ a j, (x a j ≠ 0 ↔ f a = j) ∧ (y a j ≠ 0 ↔ f a = j) ∧
        ((∃ c : L j, D a (Pi.single j c) ≠ 0) ↔ f a = j)) ∧
      ∀ i, Fintype.card {a // f a = i} = (finrank K (L i) + 1) / 2 ∧
        ∀ a b c : {a // f a = i},
          D c (Pi.single i (x a i * y b i)) = if a = b ∧ b = c then 1 else 0 := by
  obtain ⟨φ,hφ⟩ := exists_nonzero K L
  obtain ⟨z,hD,hd⟩ := multiplication φ hφ h
  obtain ⟨f,hf,hs⟩ := hd.all_odd (fun i _ => hφ i) ht (fun i _ => ho i)
  refine ⟨f, ?_, ?_⟩
  · intro a j
    rw [hD, ← component_iff φ hφ]
    exact (hf a).2 j (mem_univ _)
  · intro i
    obtain ⟨hc,hi⟩ := hs i (mem_univ _)
    refine ⟨hc, ?_⟩
    intro a b c
    rw [hD, toDual_single]
    exact hi a b c

#print axioms exists_nonzero
#print axioms output_upper
#print axioms output_all_odd

end MultProduct
