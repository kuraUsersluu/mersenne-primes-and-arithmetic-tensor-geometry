import MixedRanks

/-!
# Orthogonality on disjoint sets of components

For d in the kernel of the projection of Z on R, the product with a
column xᵢ supported on R ∪ S can be evaluated on S alone. On those
components the full pairing is nondegenerate. Its restriction has rank
at most one and vanishes if dᵢ always vanishes.
-/

namespace MultProduct

open Module Submodule Finset TraceSubrank

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem form_injective (B : V →ₗ[K] V →ₗ[K] K)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) : Function.Injective B := by
  refine (injective_iff_map_eq_zero B).mpr fun x hx => hn x fun y => ?_
  rw [hx,LinearMap.zero_apply]

private theorem orthogonal (B : V →ₗ[K] V →ₗ[K] K)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) (U W : Submodule K V)
    (h : ∀ u ∈ U, ∀ v ∈ W, B u v = 0) :
    finrank K U + finrank K W ≤ finrank K V := by
  have hu : U.map B ≤ W.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_dualAnnihilator _).mpr fun v hv => h x hx v hv
  have he := (equivMapOfInjective _ (form_injective B hn) U).finrank_eq
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [he, ← ht, add_comm (finrank K W)]
  exact Nat.add_le_add_right (finrank_mono hu) _

private theorem rank_one (B : V →ₗ[K] V →ₗ[K] K)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) (U W : Submodule K V) (a : V)
    (h : ∀ u ∈ U, ∃ c : K, ∀ v ∈ W, B u v = c * B a v) :
    finrank K U + finrank K W ≤ finrank K V + 1 := by
  have hu : U.map B ≤ W.dualAnnihilator ⊔ span K {B a} := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨c,hc⟩ := h u hu
    refine Submodule.mem_sup.mpr ⟨B u - c • B a, ?_, c • B a,
      Submodule.smul_mem _ c (mem_span_singleton_self _), sub_add_cancel _ _⟩
    refine (mem_dualAnnihilator _).mpr fun v hv => ?_
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hc v hv,sub_self]
  have he := (equivMapOfInjective _ (form_injective B hn) U).finrank_eq
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hl := (finrank_mono hu).trans (finrank_add_le_finrank_add_finrank _ _)
  have hs : finrank K (span K {B a}) ≤ 1 := finrank_span_le_card ({B a} : Set (Dual K V))
  rw [he, ← ht, add_comm (finrank K W), Nat.add_right_comm]
  exact Nat.add_le_add_right (hl.trans (Nat.add_le_add_left hs _)) _

variable {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  {φ : ∀ i, L i →ₗ[K] K} {A R S : Finset ι} [Fintype J] [DecidableEq J]
  {x y z : J → ∀ i, L i}

namespace Diagonal

theorem evaluate (h : MultProduct.Diagonal K L φ A x y z)
    (i : J) (b d : J → K) :
    form K L φ A (x i) (combine K y b) (combine K z d) = b i * d i := by
  have h₁ (j : J) : form K L φ A (x i) (y j) (combine K z d) =
      if j = i then d i else 0 := by
    have h₂ (w : ∀ i, L i) : form K L φ A (x i) (y j) w = middle K L φ A (x i) (y j) w := by
      apply sum_congr rfl
      intro a _
      rw [mul_right_comm]
    rw [h₂]
    change middle K L φ A (x i) (y j) (∑ k, d k • z k) = _
    rw [map_sum, sum_eq_single i]
    · rw [map_smul, ← h₂, h]
      by_cases he : j = i
      · subst j
        simp
      · simp [he,Ne.symm he]
    · intro k _ hk
      rw [map_smul, ← h₂, h, if_neg (fun e => hk (e.1.trans e.2).symm), smul_zero]
    · simp
  change middle K L φ A (x i) (combine K z d) (∑ j, b j • y j) = _
  rw [map_sum, sum_eq_single i]
  · rw [map_smul]
    change b i • form K L φ A (x i) (y i) (combine K z d) = _
    rw [h₁,if_pos rfl,smul_eq_mul]
  · intro j _ hj
    rw [map_smul]
    change b j • form K L φ A (x i) (y j) (combine K z d) = _
    rw [h₁,if_neg hj,smul_zero]
  · simp

theorem local_pairing (h : MultProduct.Diagonal K L φ A x y z)
    (hS : S ⊆ A) (i : J) (hs : ∀ a ∈ A, x i a ≠ 0 → a ∉ S → a ∈ R)
    (b d : J → K) (hd : d ∈ vanish K z R) :
    pairing K L φ S (x i) (restrict K y S b) (restrict K z S d) = b i * d i := by
  rw [← h.evaluate i b d]
  change pairing K L φ S (x i) (project K L S _) (project K L S _) = _
  rw [pairing_project]
  apply sum_subset hS
  intro a ha hn
  by_cases hx : x i a = 0
  · simp [hx]
  change φ a (x i a * combine K y b a * combine K z d a) = 0
  rw [(mem_vanish K z R d).mp hd a (hs a ha hx hn),mul_zero,map_zero]

variable [∀ i, FiniteDimensional K (L i)]

theorem local_zero (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ a ∈ A, φ a ≠ 0) (hS : S ⊆ A) (i : J)
    (hx : ∀ a ∈ S, x i a ≠ 0) (hs : ∀ a ∈ A, x i a ≠ 0 → a ∉ S → a ∈ R)
    (hz : ∀ d ∈ vanish K z R, d i = 0) :
    dim K y S + finrank K (remaining K z R S) ≤ finrank K (∀ a : S, L a) := by
  unfold dim
  rw [← restrict_range]
  apply orthogonal (pairing K L φ S (x i))
    (nondegenerate K L φ S (fun a ha => hφ a (hS ha)) (x i) hx)
  rintro _ ⟨b,rfl⟩ _ ⟨d,hd,rfl⟩
  rw [h.local_pairing hS i hs b d hd,hz d hd,mul_zero]

theorem local_one (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ a ∈ A, φ a ≠ 0) (hS : S ⊆ A) (i : J)
    (hx : ∀ a ∈ S, x i a ≠ 0) (hs : ∀ a ∈ A, x i a ≠ 0 → a ∉ S → a ∈ R) :
    dim K y S + finrank K (remaining K z R S) ≤ finrank K (∀ a : S, L a) + 1 := by
  unfold dim
  rw [← restrict_range]
  apply rank_one (pairing K L φ S (x i))
    (nondegenerate K L φ S (fun a ha => hφ a (hS ha)) (x i) hx) _ _
    (restrict K y S (Pi.single i 1))
  rintro _ ⟨b,rfl⟩
  refine ⟨b i, ?_⟩
  rintro _ ⟨d,hd,rfl⟩
  rw [h.local_pairing hS i hs b d hd,h.local_pairing hS i hs _ d hd,Pi.single_eq_same,one_mul]

end Diagonal

#print axioms Diagonal.local_pairing
#print axioms Diagonal.local_zero
#print axioms Diagonal.local_one

end MultProduct
