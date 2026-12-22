import MixedSupports
import OddSplice

/-!
# A diagonal on a maximal subset of exact third rank

There are exactly c(H)+1 indices active on the complement H. Any
larger list than c(H) gives a nonzero entry on the retained factors.
Appending it while modifying the retained third columns yields a
diagonal of size c(U). The new third list stays inside the old span.
-/

namespace MultProduct.MaximalProjection

open Module Finset Submodule TraceSubrank

variable {K : Type} [Field K] {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [Fintype J] [DecidableEq J]
  [∀ i, FiniteDimensional K (L i)] [DecidableEq ι]
  {A U : Finset ι} {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}
  (h : MaximalProjection K L φ A U x y z)

include h

theorem smaller :
    ∃ f g w : Fin (capacity K L U) → ∀ i, L i,
      MultProduct.Diagonal K L φ U f g w ∧ ∀ k, w k ∈ span K (Set.range z) := by
  classical
  let B := univ.filter fun j => ∃ i ∈ A \ U, x j i ≠ 0
  have hin (j : J) : j ∈ B ↔ ∃ i ∈ A \ U, x j i ≠ 0 := by simp [B]
  have hv (j : J) (hj : j ∉ B) (i : ι) (hi : i ∈ A \ U) :
      x j i = 0 ∧ y j i = 0 := by
    constructor
    · by_contra hx
      exact hj ((hin j).mpr ⟨i,hi,hx⟩)
    · by_contra hy
      exact hj ((hin j).mpr (h.swap.both j ⟨i,hi,hy⟩))
  have hk (j : J) (hj : j ∈ B) := h.detected j ((hin j).mp hj)
  have hcard := dim_eq_card y (A \ U) B (fun j hj i hi => (hv j hj i hi).2)
    (fun j hj => (hk j hj).2)
  obtain ⟨j,i,hi,hx⟩ := dim_pos x (A \ U) (h.left _ Subset.rfl
    (sdiff_nonempty.mpr h.proper.2)).le (sdiff_nonempty.mpr h.proper.2)
  have hj : j ∈ B := (hin j).mpr ⟨i,hi,hx⟩
  have hb := hcard.symm.trans (hk j hj).1
  exact h.diagonal.splice h.nonzero h.proper.1 B hb h.maximum hv

#print axioms smaller

end MultProduct.MaximalProjection
