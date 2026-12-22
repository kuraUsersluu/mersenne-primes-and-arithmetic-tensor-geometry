import MultProductComponents
import TraceProjection
import TraceCut

/-!
# Projections of a diagonal on a product of fields

The columns outside a basis of the projected middle list give a
diagonal on the complementary factors. To bound their number we
contract the original diagonal with a column of the first list.
-/

namespace MultProduct

open Finset Module Submodule TraceSubrank

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] {φ : ∀ i, L i →ₗ[K] K}
  {J : Type} [DecidableEq J] {A S : Finset ι} {x y z : J → ∀ i, L i}

namespace Diagonal

theorem swap23 (h : MultProduct.Diagonal K L φ A x y z) :
    MultProduct.Diagonal K L φ A x z y := by
  intro i j k
  have he := h i k j
  have ht : form K L φ A (x i) (z j) (y k) = form K L φ A (x i) (y k) (z j) := by
    apply sum_congr rfl
    intro s _
    rw [mul_right_comm]
  rw [ht, he]
  split <;> split <;> first | rfl | grind

theorem swap12 (h : MultProduct.Diagonal K L φ A x y z) :
    MultProduct.Diagonal K L φ A y x z := by
  intro i j k
  have he := h j i k
  have ht : form K L φ A (y i) (x j) (z k) = form K L φ A (x j) (y i) (z k) := by
    apply sum_congr rfl
    intro s _
    rw [mul_comm (y i s)]
  rw [ht, he]
  split <;> split <;> first | rfl | grind

/-- The three columns at a fixed index have a common active component. -/
theorem common (h : MultProduct.Diagonal K L φ A x y z) (a : J) :
    ∃ i ∈ A, x a i ≠ 0 ∧ y a i ≠ 0 ∧ z a i ≠ 0 := by
  by_contra hn
  have he : form K L φ A (x a) (y a) (z a) = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases hx : x a i = 0
    · simp [hx]
    by_cases hy : y a i = 0
    · simp [hy]
    have hz : z a i = 0 := by
      by_contra h'
      exact hn ⟨i, hi, hx, hy, h'⟩
    simp [hz]
  rw [h, if_pos ⟨rfl,rfl⟩] at he
  exact one_ne_zero he

variable [Fintype J]

/-- Remove a basis of the middle projection. We keep the original first
and third columns indexed by s. The new middle columns have zero projection. -/
theorem discard [DecidableEq ι] (h : MultProduct.Diagonal K L φ A x y z) (hS : S ⊆ A) :
    ∃ (s : Finset J) (w : s → ∀ i, L i),
      s.card + finrank K (span K (Set.range (project K L S ∘ y))) = Fintype.card J ∧
      (∀ j, project K L S (w j) = 0) ∧
      MultProduct.Diagonal K L φ (A \ S) (fun i : s => x i) w (fun k => z k) := by
  obtain ⟨s,w,hw,hp,he⟩ :=
    retain (project K L S) y (fun i k => middle K L φ A (x i) (z k)) h
  refine ⟨s, w, hw, hp, ?_⟩
  intro i j k
  rw [remove K L φ hS _ _ _ (hp j)]
  exact he i j k

/-- Equality in the projection bound supplies a diagonal of full size
on the remaining factors, using the indicated columns of the original lists. -/
theorem complement [DecidableEq ι] (h : MultProduct.Diagonal K L φ A x y z) (hS : S ⊆ A)
    (he : Fintype.card J = finrank K (span K (Set.range (project K L S ∘ y))) +
      capacity K L (A \ S)) :
    ∃ (s : Finset J) (w : s → ∀ i, L i),
      s.card = capacity K L (A \ S) ∧ (∀ j, project K L S (w j) = 0) ∧
      MultProduct.Diagonal K L φ (A \ S) (fun i : s => x i) w (fun k => z k) := by
  obtain ⟨s,w,hw,hp,hd⟩ := h.discard hS
  exact ⟨s,w,by omega,hp,hd⟩

variable [∀ i, FiniteDimensional K (L i)]

/-- The rank of the contracted pairing on the two projected lists is one. -/
theorem cut_support [∀ i, DecidableEq (L i)] (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (a : J) :
    let S := A.filter fun i => x a i ≠ 0
    finrank K (span K (Set.range (project K L S ∘ y))) +
      finrank K (span K (Set.range (project K L S ∘ z))) ≤ finrank K (∀ i : S, L i) + 1 := by
  intro S
  have hs : S ⊆ A := filter_subset _ _
  have hx (i : ι) (hi : i ∈ S) : x a i ≠ 0 := (mem_filter.mp hi).2
  apply cut (pairing K L φ S (x a))
    (nondegenerate K L φ S (fun i hi => hφ i (hs hi)) (x a) hx)
    (project K L S ∘ y) (project K L S ∘ z) a
  intro i j
  rw [Function.comp_apply, Function.comp_apply, pairing_project]
  rw [support_sum K L φ A (x a) (y i) (z j), h]
  by_cases hij : a = i ∧ i = j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij]

omit [∀ i, FiniteDimensional K (L i)] in
private theorem step [DecidableEq ι] (h : MultProduct.Diagonal K L φ A x y z) (hS : S ⊆ A)
    (hsmall : finrank K (span K (Set.range (project K L S ∘ y))) ≤ capacity K L S)
    (ih : ∀ (H : Type) [Fintype H] [DecidableEq H] (x y z : H → ∀ i, L i),
      MultProduct.Diagonal K L φ (A \ S) x y z → Fintype.card H ≤ capacity K L (A \ S)) :
    Fintype.card J ≤ capacity K L A := by
  obtain ⟨s,w,hw,_,hd⟩ := h.discard hS
  have hcard := ih s _ _ _ hd
  rw [Fintype.card_coe] at hcard
  have hsum : capacity K L (A \ S) + capacity K L S = capacity K L A := sum_sdiff hS
  omega

end Diagonal

/-- Every nonzero linear functional on each extension is allowed.
The extensions need not be separable. -/
theorem upper (K : Type) [Field K] {ι : Type} (L : ι → Type)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    (φ : ∀ i, L i →ₗ[K] K) (A : Finset ι) (hφ : ∀ i ∈ A, φ i ≠ 0) :
    ∀ (J : Type) [Fintype J] [DecidableEq J] (x y z : J → ∀ i, L i),
      MultProduct.Diagonal K L φ A x y z → Fintype.card J ≤ capacity K L A := by
  classical
  induction A using Finset.strongInductionOn
  · rename_i A ih
    intro J _ _ x y z h
    rcases isEmpty_or_nonempty J with hem | hne
    · simp
    let a : J := Classical.choice hne
    let S := A.filter fun i => x a i ≠ 0
    have hs : S ⊆ A := filter_subset _ _
    obtain ⟨i,hi,hx,_⟩ := h.common a
    have hiS : i ∈ S := mem_filter.mpr ⟨hi,hx⟩
    have hproper : A \ S ⊂ A :=
      ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' hi)).2 hiS⟩
    have hrest := ih _ hproper (fun j hj => hφ j (mem_sdiff.mp hj).1)
    have he : finrank K (span K (Set.range (project K L S ∘ y))) +
        finrank K (span K (Set.range (project K L S ∘ z))) ≤ finrank K (∀ i : S, L i) + 1 :=
      h.cut_support hφ a
    have hn := dimension_bound K L S
    by_cases hsmall : finrank K (span K (Set.range (project K L S ∘ y))) ≤ capacity K L S
    · exact h.step hs hsmall hrest
    · exact h.swap23.step hs (by omega) hrest

variable [Fintype J] [∀ i, FiniteDimensional K (L i)]

theorem Diagonal.projection_bound [DecidableEq ι]
    (h : MultProduct.Diagonal K L φ A x y z) (hφ : ∀ i ∈ A, φ i ≠ 0) (hS : S ⊆ A) :
    Fintype.card J ≤ finrank K (span K (Set.range (project K L S ∘ y))) +
      capacity K L (A \ S) := by
  obtain ⟨s,w,hw,_,hd⟩ := h.discard hS
  have hcard := upper K L φ (A \ S) (fun j hj => hφ j (mem_sdiff.mp hj).1) s _ _ _ hd
  rw [Fintype.card_coe] at hcard
  omega

#print axioms Diagonal.swap23
#print axioms Diagonal.swap12
#print axioms Diagonal.common
#print axioms Diagonal.discard
#print axioms Diagonal.complement
#print axioms Diagonal.cut_support
#print axioms upper
#print axioms Diagonal.projection_bound

end MultProduct
