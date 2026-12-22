import MultProductUpper

/-!
# Ranks of lists projected on subproducts

The rank is the dimension of the span of the projected list. In its
coefficient space, projecting on a union intersects the two kernels.
This gives submodularity and a dimension formula for the space remaining
on a second set when the projection on the first vanishes.
-/

namespace MultProduct

open Finset Module Submodule TraceSubrank

variable (K : Type) [Field K] {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

noncomputable abbrev dim (x : J → ∀ i, L i) (S : Finset ι) : ℕ :=
  finrank K (span K (Set.range (project K L S ∘ x)))


theorem dim_le {H : Type} [∀ i, FiniteDimensional K (L i)]
    {x : J → ∀ i, L i} {y : H → ∀ i, L i} (S : Finset ι)
    (h : ∀ j, y j ∈ span K (Set.range x)) : dim K y S ≤ dim K x S := by
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hp : project K L S (y j) ∈ (span K (Set.range x)).map (project K L S) :=
    ⟨y j,h j,rfl⟩
  rw [map_span, ← Set.range_comp] at hp
  exact hp

variable [Fintype J]

noncomputable def combine (x : J → ∀ i, L i) : (J → K) →ₗ[K] (∀ i, L i) where
  toFun a := ∑ j, a j • x j
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]

noncomputable def restrict (x : J → ∀ i, L i) (S : Finset ι) :=
  (project K L S).comp (combine K x)

noncomputable def vanish (x : J → ∀ i, L i) (S : Finset ι) :=
  LinearMap.ker (restrict K x S)

noncomputable def remaining (x : J → ∀ i, L i) (R S : Finset ι) :=
  (vanish K x R).map (restrict K x S)

variable (x : J → ∀ i, L i) (S T : Finset ι)

theorem mem_vanish (a : J → K) :
    a ∈ vanish K x S ↔ ∀ i ∈ S, combine K x a i = 0 := by
  rw [vanish, LinearMap.mem_ker]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

theorem restrict_range :
    LinearMap.range (restrict K x S) = span K (Set.range (project K L S ∘ x)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change project K L S (∑ j, a j • x j) ∈ _
    rw [map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul]
      exact smul_mem _ _ (subset_span (Set.mem_range_self (f := project K L S ∘ x) j))
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    change project K L S (∑ i : J, (Pi.single j 1 : J → K) i • x i) = _
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_smul]
    · simp

theorem dimension : dim K x S + finrank K (vanish K x S) = Fintype.card J := by
  have h := (restrict K x S).finrank_range_add_finrank_ker
  rwa [restrict_range, finrank_fintype_fun_eq_card] at h

theorem vanish_anti {R : Finset ι} (hR : R ⊆ S) : vanish K x S ≤ vanish K x R :=
  fun a h => (mem_vanish K x R a).mpr fun i hi => (mem_vanish K x S a).mp h i (hR hi)

variable [DecidableEq ι]

theorem vanish_union : vanish K x (S ∪ T) = vanish K x S ⊓ vanish K x T := by
  ext a
  simp only [Submodule.mem_inf,mem_vanish,mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem submodular : dim K x (S ∪ T) + dim K x (S ∩ T) ≤ dim K x S + dim K x T := by
  have hs := dimension K x S
  have ht := dimension K x T
  have hu := dimension K x (S ∪ T)
  have hi := dimension K x (S ∩ T)
  rw [vanish_union] at hu
  have hv := Submodule.finrank_sup_add_finrank_inf_eq (vanish K x S) (vanish K x T)
  have hw : finrank K ↥(vanish K x S ⊔ vanish K x T) ≤ finrank K (vanish K x (S ∩ T)) :=
    finrank_mono (sup_le (vanish_anti K x S inter_subset_left) (vanish_anti K x T inter_subset_right))
  omega

theorem remaining_dimension :
    finrank K (remaining K x S T) + dim K x S = dim K x (S ∪ T) := by
  let f := (restrict K x T).domRestrict (vanish K x S)
  have hf : LinearMap.range f = remaining K x S T := by
    rw [remaining, ← LinearMap.range_domRestrict]
  have hg : (LinearMap.ker f).map (vanish K x S).subtype = vanish K x (S ∪ T) := by
    rw [vanish_union]
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.property,hb⟩
    · rintro ⟨hs,ht⟩
      exact ⟨⟨a,hs⟩,ht,rfl⟩
  have he : finrank K (LinearMap.ker f) = finrank K (vanish K x (S ∪ T)) := by
    rw [← hg]
    exact (equivMapOfInjective _ (vanish K x S).subtype_injective _).finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rw [hf,he] at h
  have hs := dimension K x S
  have hu := dimension K x (S ∪ T)
  omega

#print axioms dim_le
#print axioms submodular
#print axioms remaining_dimension

end MultProduct
