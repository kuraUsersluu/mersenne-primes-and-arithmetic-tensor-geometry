import MixedRanks
import MultProductSupport

/-!
# Eliminating columns without enlarging the third span

A future projection of the third list has rank at most its previous
rank. This lets us keep equality on a smaller subset of factors.
-/

namespace MultProduct

open Module Finset Submodule TraceSubrank

variable (K : Type) [Field K] {ι J : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- A diagonal attaining the sum for a subset of factors. -/
def Full (φ : ∀ i, L i →ₗ[K] K) (A : Finset ι) : Prop :=
  ∃ x y z : Fin (capacity K L A) → ∀ i, L i, MultProduct.Diagonal K L φ A x y z

variable {K L} [∀ i, FiniteDimensional K (L i)] [Fintype J] [DecidableEq J]
  {A S T : Finset ι} {o : ι} {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}


/- Eliminate a basis of the projected second list. Every retained
third column is one of the original columns. -/
omit [∀ i, FiniteDimensional K (L i)] in
theorem Diagonal.keep_third [DecidableEq ι]
    (h : MultProduct.Diagonal K L φ A x y z) (ht : Fintype.card J = capacity K L A)
    (hs : S ⊆ A) (he : dim K y S = capacity K L S) :
    ∃ f g w : Fin (capacity K L (A \ S)) → ∀ i, L i,
      MultProduct.Diagonal K L φ (A \ S) f g w ∧ ∀ k, w k ∈ span K (Set.range z) := by
  obtain ⟨s,w,hc,_,hd⟩ := h.complement_of_maximum ht hs he
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hc)).symm
  refine ⟨fun i => x (e i),w ∘ e,fun k => z (e k),?_,fun k =>
    subset_span (Set.mem_range_self _)⟩
  intro i j k
  simpa using hd (e i) (e j) (e k)

#print axioms Diagonal.keep_third

end MultProduct
