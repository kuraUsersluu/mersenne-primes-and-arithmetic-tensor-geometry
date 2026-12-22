import HullPairSpace

/-!
# The two possible graphs of a binary functional

On mixed products each slice of the cubic functional f is either zero
or β. A nonzero slice at l forces every edge from l away from i to have
value one. Symmetry then makes the values on the remaining edges equal.
-/

namespace BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

theorem star_or_clique (X : (Fin n → K) →ₗ[K] L) (U : Submodule K L) (i : Fin n)
    (f β : L →ₗ[K] K)
    (hm : ∀ r s, r ≠ s → column X r * column X s ∈ U)
    (hz : ∀ r, r ≠ i → β (column X i * column X r) = 0)
    (hr : ∀ r, r ≠ i → ∃ s, s ≠ r ∧ β (column X r * column X s) ≠ 0)
    (hle : ∃ l, l ≠ i ∧ ∀ u ∈ U, f (column X l * u) = β u)
    (hF : ∀ r, (∀ u ∈ U, f (column X r * u) = 0) ∨
      (∀ u ∈ U, f (column X r * u) = β u)) :
    ∃ c : Fin n, ∀ r s, r ≠ s → β (column X r * column X s) =
      if i = r ∨ i = s then 0 else if c = i ∨ c = r ∨ c = s then 1 else 0 := by
  obtain ⟨l, hli, hl⟩ := hle
  have hp (r) : ∃ b : K, ∀ u ∈ U, f (column X r * u) = b * β u := by
    rcases hF r with h | h
    · exact ⟨0, fun u hu => by rw [h u hu, zero_mul]⟩
    · exact ⟨1, fun u hu => by rw [h u hu, one_mul]⟩
  choose p hp using hp
  have hedge {r s : Fin n} (hrs : r ≠ s) (hsl : s ≠ l) :
      β (column X r * column X s) = p r * β (column X l * column X s) := by
    rw [← hl _ (hm _ _ hrs), ← hp r _ (hm _ _ hsl.symm), mul_left_comm]
  have hone {r : Fin n} (hri : r ≠ i) (hrl : r ≠ l) :
      β (column X l * column X r) = 1 := by
    apply (show ∀ a : K, a ≠ 0 → a = 1 by decide)
    intro he
    obtain ⟨s, hsr, hs⟩ := hr r hri
    apply hs
    rw [mul_comm]
    rw [hedge hsr hrl, he, mul_zero]
  have hval {r s : Fin n} (hrs : r ≠ s) (hsi : s ≠ i) (hsl : s ≠ l) :
      β (column X r * column X s) = p r := by
    rw [hedge hrs hsl, hone hsi hsl, mul_one]
  have hconst : ∃ b : K, ∀ r, r ≠ i → r ≠ l → p r = b := by
    by_cases hh : ∃ s : Fin n, s ≠ i ∧ s ≠ l
    · obtain ⟨s, hsi, hsl⟩ := hh
      refine ⟨p s, ?_⟩
      intro r hri hrl
      by_cases hrs : r = s
      · rw [hrs]
      rw [← hval hrs hsi hsl, mul_comm, hval (Ne.symm hrs) hri hrl]
    exact ⟨0, fun r hri hrl => (hh ⟨r,hri,hrl⟩).elim⟩
  obtain ⟨b, hb⟩ := hconst
  refine ⟨if b = 1 then i else l, ?_⟩
  intro r s hrs
  by_cases hir : i = r
  · subst r
    simpa using hz s (Ne.symm hrs)
  by_cases his : i = s
  · subst s
    simpa [mul_comm] using hz r hrs
  rw [if_neg (not_or.mpr ⟨hir, his⟩)]
  by_cases hlr : l = r
  · subst r
    rw [hone (Ne.symm his) (Ne.symm hrs)]
    split <;> simp
  by_cases hls : l = s
  · subst s
    rw [mul_comm, hone (Ne.symm hir) hrs]
    split <;> simp
  rw [hval hrs (Ne.symm his) (Ne.symm hls), hb r (Ne.symm hir) (Ne.symm hlr)]
  rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) b with rfl | rfl <;>
    simp [hli, hlr, hls]

#print axioms star_or_clique

end BinaryHull
