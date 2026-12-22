import Mathlib.Data.Fin.Tuple.Sort

/-!
# Selecting disjoint pairs and singletons for one block

Arrange the free coordinates in a list of length N, beginning with the
block I in order of increasing alphabet size. Take the first j coordinates
as left members and the last k as partners of the first k left members.
The two lists are disjoint because j + k ≤ N. In every internal pair
the positions differ by N − k ≥ M, where an alphabet size occurs at most
M times in the block. The two sizes must therefore differ.
-/

namespace GridBlock

open Finset

private theorem sorted_indices (I : Finset ℕ) (L : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, (∀ a, a < I.card → f a ∈ I) ∧
      (∀ a b, a < I.card → b < I.card → f a = f b → a = b) ∧
      (∀ a b, a ≤ b → b < I.card → L (f a) ≤ L (f b)) := by
  let q : Fin I.card ↪o ℕ := I.orderEmbOfFin rfl
  let σ := Tuple.sort (fun i => L (q i))
  let f (a : ℕ) := if h : a < I.card then q (σ ⟨a,h⟩) else 0
  have hf (a : ℕ) (ha : a < I.card) : f a = q (σ ⟨a,ha⟩) := dif_pos ha
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a ha
    rw [hf a ha]
    exact I.orderEmbOfFin_mem rfl _
  · intro a b ha hb h
    rw [hf a ha, hf b hb] at h
    exact congrArg Fin.val (σ.injective (q.injective h))
  · intro a b hab hb
    have ha := lt_of_le_of_lt hab hb
    rw [hf a ha, hf b hb]
    exact Tuple.monotone_sort (fun i => L (q i))
      (show (⟨a,ha⟩ : Fin I.card) ≤ ⟨b,hb⟩ from hab)

private theorem different {I : Finset ℕ} {L f : ℕ → ℕ} {M : ℕ}
    (hm : ∀ v, (I.filter fun i => L i = v).card ≤ M)
    (hf : ∀ a, a < I.card → f a ∈ I)
    (hinj : ∀ a b, a < I.card → b < I.card → f a = f b → a = b)
    (hmono : ∀ a b, a ≤ b → b < I.card → L (f a) ≤ L (f b))
    (a b : ℕ) (hab : a + M ≤ b) (hb : b < I.card) : L (f a) ≠ L (f b) := by
  intro he
  -- Equal endpoints would give M + 1 distinct coordinates of one size.
  let g := fun t => f (a+t)
  have hg : Set.InjOn g (↑(range (M+1)) : Set ℕ) := by
    intro t ht u hu h
    have ht' := mem_range.mp ht
    have hu' := mem_range.mp hu
    exact Nat.add_left_cancel (hinj (a+t) (a+u) (by omega) (by omega) h)
  have hs : (range (M+1)).image g ⊆ I.filter fun i => L i = L (f a) := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    rw [mem_range] at ht
    refine mem_filter.mpr ⟨hf (a+t) (by omega), le_antisymm ?_ ?_⟩
    · exact (hmono (a+t) b (by omega) hb).trans he.ge
    · exact hmono a (a+t) (by omega) (by omega)
  have h := (card_le_card hs).trans (hm _)
  rw [card_image_of_injOn hg, card_range] at h
  exact Nat.not_succ_le_self M h

/-- The first j entries are in I. The next k entries pair with the first
k, leaving j − k singletons. A partner inside I must have a different
alphabet size. All j + k entries are distinct members of U. -/
theorem choose (U I : Finset ℕ) (L : ℕ → ℕ) (j k M : ℕ)
    (hI : I ⊆ U) (hj : j ≤ I.card) (hkj : k ≤ j) (hN : j+k ≤ U.card)
    (hM : k+M ≤ U.card) (hm : ∀ v, (I.filter fun i => L i = v).card ≤ M) :
    ∃ e : ℕ → ℕ, (∀ a, a < j+k → e a ∈ U) ∧
      (∀ a b, a < j+k → b < j+k → e a = e b → a = b) ∧
      (∀ a, a < j → e a ∈ I) ∧
      (∀ a, a < k → e (j+a) ∈ I → L (e a) ≠ L (e (j+a))) := by
  obtain ⟨f,hf,hfi,hmono⟩ := sorted_indices I L
  obtain ⟨g,hg,hgi,_⟩ := sorted_indices (U \ I) L
  -- Skip the unused middle segment when numbering the selected coordinates.
  let pos (a : ℕ) := if a < j then a else a + (U.card - (j+k))
  have hpos (a : ℕ) (ha : a < j+k) : pos a < U.card := by
    unfold pos
    split <;> omega
  have hpi (a b : ℕ) (h : pos a = pos b) : a = b := by
    unfold pos at h
    split at h <;> split at h <;> omega
  let e (a : ℕ) := if pos a < I.card then f (pos a) else g (pos a - I.card)
  have hrest (a : ℕ) (ha : a < j+k) : pos a - I.card < (U \ I).card ∨ pos a < I.card := by
    rw [card_sdiff_of_subset hI]
    have := hpos a ha
    omega
  have he (a : ℕ) (ha : a < j+k) : e a ∈ U ∧ (e a ∈ I ↔ pos a < I.card) := by
    unfold e
    split
    · rename_i h
      exact ⟨hI (hf _ h), iff_of_true (hf _ h) h⟩
    · rename_i h
      have hout := mem_sdiff.mp (hg _ ((hrest a ha).resolve_right h))
      exact ⟨hout.1, iff_of_false hout.2 h⟩
  refine ⟨e, fun a ha => (he a ha).1, ?_, ?_, ?_⟩
  · intro a b ha hb heq
    have same : pos a < I.card ↔ pos b < I.card := by
      rw [← (he a ha).2, ← (he b hb).2, heq]
    apply hpi
    unfold e at heq
    by_cases h : pos a < I.card
    · rw [if_pos h, if_pos (same.mp h)] at heq
      exact hfi _ _ h (same.mp h) heq
    · have h' := mt same.mpr h
      rw [if_neg h, if_neg h'] at heq
      have := hgi _ _ ((hrest a ha).resolve_right h) ((hrest b hb).resolve_right h') heq
      omega
  · intro a ha
    apply (he a (by omega)).2.mpr
    rw [show pos a = a from if_pos ha]
    omega
  · intro a ha hpartner
    have hl : pos a = a := if_pos (by omega : a < j)
    have hr : pos (j+a) = j+a+(U.card-(j+k)) := if_neg (by omega : ¬j+a < j)
    have hleft : pos a < I.card := by omega
    have hright := (he (j+a) (by omega)).2.mp hpartner
    unfold e
    rw [if_pos hleft, if_pos hright]
    exact different hm hf hfi hmono _ _ (by omega) hright

#print axioms choose

end GridBlock
