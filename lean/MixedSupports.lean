import MixedRegular
import MixedOrthogonal
import MixedCard

/-!
# Supports outside a maximal subset of exact third rank

Let U have exact third rank. Suppose every nonempty set off U has
strictly larger second rank and every proper strict superset of U
has strictly larger third rank. Any first column active off U is
nonzero on the whole complement. The corresponding coordinate is
detected by the kernel of the third projection on U.
-/

namespace MultProduct

open Module Finset TraceSubrank

variable {K : Type} [Field K] {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [Fintype J] [DecidableEq J]
  [∀ i, FiniteDimensional K (L i)] [DecidableEq ι]
  {A U : Finset ι} {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}

/-- The assumptions for removing the complement of U. -/
structure MaximalProjection (K : Type) [Field K] (L : ι → Type)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (φ : ∀ i, L i →ₗ[K] K) (A U : Finset ι) [DecidableEq ι]
    (x y z : J → ∀ i, L i) : Prop where
  diagonal : MultProduct.Diagonal K L φ A x y z
  nonzero : ∀ i ∈ A, φ i ≠ 0
  maximum : Fintype.card J = capacity K L A
  proper : U ⊂ A
  exact_rank : dim K z U = capacity K L U
  left : ∀ S ⊆ A \ U, S.Nonempty → capacity K L S < dim K x S
  right : ∀ S ⊆ A \ U, S.Nonempty → capacity K L S < dim K y S
  maximal : ∀ T, U ⊆ T → T ⊆ A → dim K z T = capacity K L T → T = U ∨ T = A

namespace MaximalProjection

variable (h : MaximalProjection K L φ A U x y z)
include h

omit [∀ i, FiniteDimensional K (L i)] in
theorem swap : MaximalProjection K L φ A U y x z :=
  ⟨h.diagonal.swap12,h.nonzero,h.maximum,h.proper,h.exact_rank,h.right,h.left,h.maximal⟩

theorem cover (j : J) (ha : ∃ i ∈ A \ U, x j i ≠ 0) :
    ∀ i ∈ A \ U, x j i ≠ 0 := by
  classical
  let R := (A \ U).filter fun i => x j i ≠ 0
  have hr : R ⊆ A \ U := filter_subset _ _
  have hs : R ⊆ A := hr.trans sdiff_subset
  obtain ⟨i,hi,hx⟩ := ha
  have hn : i ∈ R := mem_filter.mpr ⟨hi,hx⟩
  have hv := h.right R hr ⟨i,hn⟩
  have hmax : ∀ a ∈ A, x j a ≠ 0 → a ∉ R → a ∈ U := by
    intro a h₁ h₂ h₃
    by_contra hu
    exact h₃ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₁,hu⟩,h₂⟩)
  have he := h.diagonal.local_one h.nonzero hs j (fun a h' => (mem_filter.mp h').2) hmax
  have hd := dimension_bound K L R
  have hf := remaining_dimension K z U R
  rw [h.exact_rank] at hf
  have hu : U ∪ R ⊆ A := union_subset h.proper.1 hs
  have hc : capacity K L (U ∪ R) = capacity K L U + capacity K L R :=
    sum_union (disjoint_left.mpr fun _ ha' hb => (mem_sdiff.mp (hr hb)).2 ha')
  have hl : capacity K L (U ∪ R) ≤ dim K z (U ∪ R) :=
    h.diagonal.swap23.projection_lower h.nonzero h.maximum hu
  have ha' := h.maximal (U ∪ R) subset_union_left hu (by omega)
  have ht : U ∪ R = A := ha'.resolve_left fun e =>
    (mem_sdiff.mp hi).2 (e ▸ mem_union_right U hn)
  intro k hk
  have hm : k ∈ U ∪ R := ht.symm ▸ (mem_sdiff.mp hk).1
  exact (mem_filter.mp ((mem_union.mp hm).resolve_left (mem_sdiff.mp hk).2)).2

theorem detected (j : J) (ha : ∃ i ∈ A \ U, x j i ≠ 0) :
    dim K y (A \ U) = capacity K L (A \ U) + 1 ∧
    ∀ b ∈ vanish K y (A \ U), b j = 0 := by
  have hs : A \ U ⊆ A := sdiff_subset
  have hl := h.right _ Subset.rfl (sdiff_nonempty.mpr h.proper.2)
  have hr := remaining_dimension K z U (A \ U)
  rw [union_sdiff_of_subset h.proper.1,h.exact_rank] at hr
  have hsum : capacity K L (A \ U) + capacity K L U = capacity K L A := sum_sdiff h.proper.1
  have ht : capacity K L A ≤ dim K z A :=
    h.diagonal.swap23.projection_lower h.nonzero h.maximum Subset.rfl
  have hd := dimension_bound K L (A \ U)
  have hf : ∀ i ∈ A, x j i ≠ 0 → i ∉ A \ U → i ∈ U := by
    intro i hi _ hn
    exact Classical.byContradiction fun he' => hn (mem_sdiff.mpr ⟨hi,he'⟩)
  have hx := h.cover j ha
  have hq := h.diagonal.local_one h.nonzero hs j hx hf
  refine ⟨by omega, ?_⟩
  have hex : ∃ d ∈ vanish K z U, d j ≠ 0 := by
    by_contra! hz
    have he := h.diagonal.local_zero h.nonzero hs j hx hf hz
    omega
  obtain ⟨d,hd',hne'⟩ := hex
  intro b hb
  have hval := h.diagonal.local_pairing hs j hf b d hd'
  rw [show restrict K y (A \ U) b = 0 from hb,map_zero,LinearMap.zero_apply] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_right hne'

theorem both (j : J) (ha : ∃ i ∈ A \ U, x j i ≠ 0) : ∃ i ∈ A \ U, y j i ≠ 0 := by
  by_contra! hz
  have hb : Pi.single j 1 ∈ vanish K y (A \ U) := by
    apply (mem_vanish K y _ _).mpr
    intro i hi
    change (∑ k : J, (Pi.single j 1 : J → K) k • y k) i = 0
    rw [sum_eq_single j]
    · simp [hz i hi]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,zero_smul]
    · simp
  have hv := (h.detected j ha).2 _ hb
  rw [Pi.single_eq_same] at hv
  exact one_ne_zero hv

#print axioms swap
#print axioms cover
#print axioms detected
#print axioms both

end MaximalProjection

end MultProduct
