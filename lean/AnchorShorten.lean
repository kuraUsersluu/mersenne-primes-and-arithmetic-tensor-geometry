import AnchorRatios

/-!
# Shortening a triple with unequal column ratios

After deleting a coordinate in all lists, its first column can be added
to any remaining first column. The other two lists have zero there, so
the trilinear identity is unchanged. This changes just one ratio.
-/

namespace BinaryAnchor.Triple

open BinaryHull

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
  {X Y Z : (Fin (m+1) → K) →ₗ[K] L} {f : L →ₗ[K] K} (h : Triple X Y Z f)

include h

theorem remove_triple (a : Fin (m+1)) :
    Triple (removeColumn X a) (removeColumn Y a) (removeColumn Z a) f := by
  constructor
  intro u v w
  simp only [removeColumn, LinearMap.comp_apply, h.tri]
  rw [Fin.sum_univ_succAbove _ a]
  simp

theorem shorten (hm : 2 ≤ m) :
    ∃ (X' Y' Z' : (Fin m → K) →ₗ[K] L) (f' : L →ₗ[K] K),
      Triple X' Y' Z' f' ∧ ∃ i j : Fin m, ratio X' Y' i ≠ ratio X' Y' j := by
  let a : Fin (m+1) := 0
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := fun h' => Nat.zero_ne_one (congrArg Fin.val h')
  let X₀ := removeColumn X a
  let Y₀ := removeColumn Y a
  let Z₀ := removeColumn Z a
  have h₀ : Triple X₀ Y₀ Z₀ f := h.remove_triple a
  by_cases he : ratio X₀ Y₀ i = ratio X₀ Y₀ j
  · let g : (Fin m → K) →ₗ[K] K := LinearMap.proj i
    let X₁ := X₀ + g.smulRight (column X a)
    have h₁ : Triple X₁ Y₀ Z₀ f := by
      constructor
      intro u v w
      have hz : f (column X a * Y₀ v * Z₀ w) = 0 := by
        rw [mul_assoc, mul_comm]
        change f (Y (insertZero a v) * Z (insertZero a w) * column X a) = 0
        rw [h.cycle.on_column, insertZero_same, zero_mul]
      change f ((X₀ u + u i • column X a) * Y₀ v * Z₀ w) = _
      rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul,
        hz, smul_zero, add_zero, h₀.tri]
    refine ⟨X₁, Y₀, Z₀, f, h₁, i, j, ?_⟩
    have hcol (l : Fin m) :
        column X₁ l = column X₀ l + ((Pi.single l 1 : Fin m → K) i) • column X a := rfl
    intro he'
    unfold ratio at he he'
    rw [hcol, hcol, Pi.single_eq_same, one_smul, Pi.single_eq_of_ne hij, zero_smul,
      add_zero, ← he] at he'
    have hc := (div_left_inj' (h₀.swap.nonzero i)).mp he'
    exact h.nonzero a (add_left_cancel (hc.trans (add_zero _).symm))
  exact ⟨X₀, Y₀, Z₀, f, h₀, i, j, he⟩

#print axioms remove_triple
#print axioms shorten

end BinaryAnchor.Triple
