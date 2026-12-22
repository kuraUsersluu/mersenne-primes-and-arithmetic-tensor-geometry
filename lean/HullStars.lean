import HullStarsGraph
import HullStarsSpace

/-!
# The star and clique obstruction

Two labels with the same proper star center agree on every row outside
three vertices. Since any two rows generate the mixed products, those
labels would have to coincide on all edges. The dimension argument then
rules out the remaining star and clique configurations.
-/

namespace BinaryHull

open Finset Module Submodule

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (U : Submodule K L) (β : Fin n → L →ₗ[K] K)

namespace Stars

private theorem distinct_centers (hn : 7 ≤ n)
    (hm : ∀ i j, i ≠ j → column X i * column X j ∈ U)
    (hpair : ∀ a b, a ≠ b → ∀ f : L →ₗ[K] K,
      (∀ i, i ≠ a → f (column X a * column X i) = 0) →
      (∀ i, i ≠ b → f (column X b * column X i) = 0) → ∀ u ∈ U, f u = 0)
    (c : Fin n → Fin n)
    (hβ : ∀ i r s, r ≠ s → β i (column X r * column X s) = value c i r s) :
    Distinct c := by
  intro i j hi hj hc
  by_contra hij
  have hci : c j ≠ i := hc ▸ hi
  let T : Finset (Fin n) := {i, j, c j}
  have ht : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem (by simp [hij, hci.symm]), card_pair hj.symm]
  have hlarge : 1 < ((univ : Finset (Fin n)) \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hlarge
  have row (r : Fin n) (hr : r ∈ (univ : Finset (Fin n)) \ T)
      (s : Fin n) (hs : s ≠ r) : (β i - β j) (column X r * column X s) = 0 := by
    have hr' := (mem_sdiff.mp hr).2
    simp only [T, mem_insert, mem_singleton, not_or] at hr'
    obtain ⟨hri, hrj, hrc⟩ := hr'
    rw [LinearMap.sub_apply, hβ i r s hs.symm, hβ j r s hs.symm, sub_eq_zero]
    by_cases hsc : c j = s
    · subst s
      simp [value, hc, hci.symm, hj.symm, Ne.symm hri, Ne.symm hrj]
    simp [value, hc, hci, hj, Ne.symm hrc, hsc]
  have he := hpair a b hab (β i - β j) (row a ha) (row b hb) _ (hm i (c j) hci.symm)
  rw [LinearMap.sub_apply, hβ i _ _ hci.symm, hβ j _ _ hci.symm, sub_eq_zero] at he
  simp [value, Ne.symm hij, hj.symm] at he

end Stars

/-- Such labelings cannot be induced by linear functionals on an
eight-dimensional mixed-product space for seven columns, or on the
corresponding space of dimension n+1 for any n ≥ 7. -/
theorem stars_impossible [FiniteDimensional K L]
    (hn : 7 ≤ n) (hX : Function.Injective X) (hu : finrank K U = n + 1)
    (hm : ∀ i j, i ≠ j → column X i * column X j ∈ U)
    (hpair : ∀ a b, a ≠ b → ∀ f : L →ₗ[K] K,
      (∀ i, i ≠ a → f (column X a * column X i) = 0) →
      (∀ i, i ≠ b → f (column X b * column X i) = 0) → ∀ u ∈ U, f u = 0)
    (hβ : ∀ i, ∃ c : Fin n, ∀ r s, r ≠ s →
      β i (column X r * column X s) =
        if i = r ∨ i = s then 0 else if c = i ∨ c = r ∨ c = s then 1 else 0) :
    False := by
  choose c hv using hβ
  have hv' (i r s : Fin n) (hrs : r ≠ s) :
      β i (column X r * column X s) = Stars.value c i r s := hv i r s hrs
  have hc := Stars.distinct_centers X U β hn hm hpair c hv'
  obtain ⟨a, b, e, hab, hgood⟩ := Stars.good_pair hn hc
  have hzero (i : Fin n) (hib : i ≠ b) (hie : i ≠ e) (d : Fin n) (hda : d ≠ a) (hdb : d ≠ b) :
      β i (column X a * column X d) - β i (column X b * column X d) =
        (if i = a then -(1 : K) else 0) := by
    rw [hv' i _ _ hda.symm, hv' i _ _ hdb.symm]
    exact hgood i hib hie d hda hdb
  obtain ⟨T, hT, hz⟩ := Stars.common_zeros X U β hX hm a b e hab hzero
  apply Stars.dimension_contradiction U β hn hu _ b e T hT hz
  intro v hsum
  apply Stars.weights_constant hn hc v
  intro r s hrs
  have h := hsum _ (hm r s hrs)
  simp_rw [fun i => hv' i r s hrs] at h
  exact h

#print axioms stars_impossible

end BinaryHull
