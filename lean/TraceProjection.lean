import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Eliminating projected columns on a diagonal

Choose a basis from the projected second columns. From every other second
column subtract a linear combination of the chosen columns. Pairings with
the surviving first and third columns are unchanged. The new second
columns lie in the kernel of the projection.
-/

namespace TraceSubrank

open Submodule Module
variable {K V W J : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype J]

/-- The number of retained columns is the dimension of the projection
kernel in the coefficient space. -/
theorem retain [DecidableEq J] (p : V →ₗ[K] W) (y : J → V)
    (B : J → J → V →ₗ[K] K)
    (h : ∀ i j k, B i k (y j) = if i = j ∧ j = k then 1 else 0) :
    ∃ (s : Finset J) (w : s → V),
      s.card + finrank K (span K (Set.range (p ∘ y))) = Fintype.card J ∧
      (∀ j, p (w j) = 0) ∧
      ∀ i j k : s, B i k (w j) = if i = j ∧ j = k then 1 else 0 := by
  classical
  have h0 : LinearIndepOn K (p ∘ y) ∅ := linearIndepOn_empty _ _
  obtain ⟨b,_,_,hs,hl⟩ := exists_linearIndepOn_extension h0 (Set.empty_subset Set.univ)
  rw [Set.image_univ] at hs
  have hspan : span K ((p ∘ y) '' b) = span K (Set.range (p ∘ y)) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (span_le.mpr hs)
  have hb : finrank K (span K (Set.range (p ∘ y))) = Fintype.card b := by
    rw [← hspan]
    have he : Set.range (fun i : b => p (y i)) = (p ∘ y) '' b := by
      ext w
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
    rw [← he]
    exact finrank_span_eq_card hl
  let s := b.toFinsetᶜ
  have hmem (i : s) : (i : J) ∉ b := by
    simpa only [s, Finset.mem_compl, Set.mem_toFinset] using i.property
  have e (j : s) : ∃ a ∈ span K (y '' b), p a = p (y j) := by
    have hm : p (y j) ∈ (span K (y '' b)).map p := by
      rw [Submodule.map_span, Set.image_image]
      exact hs (Set.mem_range_self (f := p ∘ y) (j : J))
    exact hm
  choose a ha he using e
  refine ⟨s,fun j => y j - a j, ?_, fun j => by rw [map_sub, he, sub_self], ?_⟩
  · rw [hb]
    simp [s, Finset.card_compl, Fintype.card_subtype_le]
  · intro i j k
    have hz : B i k (a j) = 0 := by
      have ha' := ha j
      generalize a j = t at ha' ⊢
      induction ha' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r,hr,rfl⟩ := hz
        have hi : (i : J) ≠ r := fun eq => hmem i (eq.symm ▸ hr)
        rw [h, if_neg (fun h => hi h.1)]
      | zero => exact map_zero _
      | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c _ _ hu => rw [map_smul, hu, smul_zero]
    rw [map_sub, hz, sub_zero, h]
    simp only [Subtype.val_inj]

#print axioms retain

end TraceSubrank
