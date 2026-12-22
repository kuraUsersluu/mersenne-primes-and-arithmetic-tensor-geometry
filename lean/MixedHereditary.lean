import MixedComplement
import Mathlib.Data.Finset.Max

/-!
# Equality of one projected rank splits the product

Suppose an attaining diagonal has third rank c(S) on a subset S.
Choose a smallest intermediate product having such a diagonal. Its
first two ranks are strict on every nonempty subset disjoint from S.
If the intermediate product is larger than S, a maximal proper subset
of exact third rank yields another reduction and a contradiction.
-/

namespace MultProduct

open Module Finset Submodule TraceSubrank

variable {K : Type} [Field K] {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [Fintype J] [DecidableEq J]
  [∀ i, FiniteDimensional K (L i)] [DecidableEq ι]
  {A U S : Finset ι} {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}

private def Fits (K : Type) [Field K] (L : ι → Type)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (φ : ∀ i, L i →ₗ[K] K) (U S : Finset ι) : Prop :=
  ∃ f g w : Fin (capacity K L U) → ∀ i, L i, MultProduct.Diagonal K L φ U f g w ∧
    dim K w S ≤ capacity K L S

private theorem Diagonal.strict_off (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (hs : S ⊆ A) (he : dim K z S ≤ capacity K L S)
    (hmin : ∀ T ⊂ A, S ⊆ T → ¬Fits K L φ T S)
    (R : Finset ι) (hr : R ⊆ A \ S) (hn : R.Nonempty) :
    capacity K L R < dim K y R := by
  have ha : R ⊆ A := hr.trans sdiff_subset
  apply lt_of_le_of_ne (h.projection_lower hφ ht ha)
  intro hf
  obtain ⟨i,hi⟩ := hn
  have hp : A \ R ⊂ A := ⟨sdiff_subset,fun m => (mem_sdiff.mp (m (ha hi))).2 hi⟩
  have hu : S ⊆ A \ R :=
    fun j hj => mem_sdiff.mpr ⟨hs hj, fun hh => (mem_sdiff.mp (hr hh)).2 hj⟩
  obtain ⟨f,g,w,hd,hz⟩ := h.keep_third ht ha hf.symm
  exact hmin _ hp hu ⟨f,g,w,hd,(dim_le K S hz).trans he⟩

private theorem Diagonal.minimal_rank (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (hs : S ⊆ A) (he : dim K z S ≤ capacity K L S)
    (hmin : ∀ T ⊂ A, S ⊆ T → ¬Fits K L φ T S) : A = S := by
  classical
  by_contra hn
  let P (T : Finset ι) := S ⊆ T ∧ T ⊂ A ∧ dim K z T = capacity K L T
  let F := A.powerset.filter P
  have hm {T : Finset ι} : T ∈ F ↔ P T := by
    rw [show F = A.powerset.filter P from rfl,mem_filter,mem_powerset]
    exact ⟨And.right,fun e => ⟨e.2.1.1,e⟩⟩
  have hf : F.Nonempty :=
    ⟨S,hm.mpr ⟨Subset.rfl,⟨hs,fun ha => hn (Subset.antisymm ha hs)⟩,
      le_antisymm he (h.swap23.projection_lower hφ ht hs)⟩⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image F card hf
  obtain ⟨hsu,hu,he'⟩ := hm.mp hU
  have hr : A \ U ⊆ A \ S :=
    fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun hh => (mem_sdiff.mp hi).2 (hsu hh)⟩
  have m : MaximalProjection K L φ A U x y z := by
    refine ⟨h,hφ,ht,hu,he',fun R hR =>
      h.swap12.strict_off hφ ht hs he hmin R (hR.trans hr),
      fun R hR => h.strict_off hφ ht hs he hmin R (hR.trans hr),?_⟩
    intro T h₁ h₂ h₃
    by_cases ha : A ⊆ T
    · exact Or.inr (Subset.antisymm h₂ ha)
    have hm' := hmax T (hm.mpr ⟨hsu.trans h₁,⟨h₂,ha⟩,h₃⟩)
    exact Or.inl (eq_of_subset_of_card_le h₁ hm').symm
  obtain ⟨f,g,w,hd,hz⟩ := m.smaller
  exact hmin _ hu hsu ⟨f,g,w,hd,(dim_le K S hz).trans he⟩

omit [DecidableEq ι] in
theorem Diagonal.hereditary (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (hs : S ⊆ A) (he : dim K z S = capacity K L S) : Full K L φ S := by
  classical
  let F := A.powerset.filter fun U => S ⊆ U ∧ Fits K L φ U S
  have hm {U : Finset ι} : U ∈ F ↔ U ⊆ A ∧ S ⊆ U ∧ Fits K L φ U S := by
    simp only [F,mem_filter,mem_powerset]
  have hf : F.Nonempty := by
    let e := (Fintype.equivFinOfCardEq ht).symm
    refine ⟨A,hm.mpr ⟨Subset.rfl,hs,x ∘ e,y ∘ e,z ∘ e,fun i j k => ?_,?_⟩⟩
    · simpa using h (e i) (e j) (e k)
    · apply le_trans _ he.le
      exact dim_le K S fun i => subset_span (Set.mem_range_self (e i))
  obtain ⟨U,hU,hmin⟩ := exists_min_image F card hf
  obtain ⟨hu,hs',f,g,w,hd,hz⟩ := hm.mp hU
  have hsub : ∀ T ⊂ U, S ⊆ T → ¬Fits K L φ T S := by
    intro T hp ht' hf'
    exact (card_lt_card hp).not_ge (hmin T (hm.mpr ⟨hp.1.trans hu,ht',hf'⟩))
  have he' := hd.minimal_rank (fun i hi => hφ i (hu hi)) (Fintype.card_fin _) hs' hz hsub
  exact he' ▸ (show Full K L φ U from ⟨f,g,w,hd⟩)

theorem Diagonal.split (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (hs : S ⊆ A) (he : dim K z S = capacity K L S) :
    Full K L φ S ∧ Full K L φ (A \ S) := by
  obtain ⟨f,g,w,hd,_⟩ := h.swap23.keep_third ht hs he
  exact ⟨h.hereditary hφ ht hs he,⟨f,g,w,hd⟩⟩

#print axioms Diagonal.hereditary
#print axioms Diagonal.split

end MultProduct
