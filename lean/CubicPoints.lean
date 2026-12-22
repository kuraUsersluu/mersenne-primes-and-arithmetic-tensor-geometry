import CubicEquation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Generation and distinct points on the cubic

The linear expression for T uᵢ recovers uᵢ from T and R. Its specialization
at αᵢ = 0 rules out repeated points at the origin. Nonsingularity at the
origin supplies a further affine point.
-/

namespace ProjectedCubic

open IntermediateField

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  {T R : L} {u : I → L} {A : I → I → K} {α β : I → K} {γ ε δ ζ : K}

theorem recover_column (hi : LinearIndependent K (family T u))
    (ht : ∀ i, T * u i = R + α i • u i + β i • T) (i : I) :
    u i = (R + algebraMap K L (β i) * T) / (T - algebraMap K L (α i)) := by
  apply (eq_div_iff (nonscalar hi (α i))).mpr
  have h := ht i
  simp only [Algebra.smul_def] at h
  linear_combination h

theorem points_injective (hi : LinearIndependent K (family T u))
    (ht : ∀ i, T * u i = R + α i • u i + β i • T) :
    Function.Injective (fun i => (α i, -(α i * β i))) := by
  intro i j he
  have ha : α i = α j := congrArg Prod.fst he
  have hb : -(α i * β i) = -(α j * β j) := congrArg Prod.snd he
  by_cases hz : α i = 0
  · apply distinct_mod_scalars hi (β i - β j)
    have hT : T ≠ 0 := hi.ne_zero (some none)
    apply mul_left_cancel₀ hT
    rw [mul_sub, ht i, ht j, ← ha, hz, zero_smul, zero_smul, map_sub, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [← ha] at hb
  have hβ : β i = β j := mul_left_cancel₀ hz (neg_inj.mp hb)
  have heq : u i = u j := by rw [recover_column hi ht i, recover_column hi ht j, ha, hβ]
  exact Option.some.inj (Option.some.inj (show some (some i) = some (some j) from
    hi.injective heq))

/-- On this cubic nonsingularity at (0,0) is exactly ε ≠ 0 or ζ ≠ 0. -/
theorem extra_point
    (hz : ∀ i, ζ = β i * (α i * (γ + β i) + ε) - α i * (α i + δ))
    (ho : ε ≠ 0 ∨ ζ ≠ 0) :
    ∃ y : K, Equation γ ε δ ζ 0 y ∧ ∀ i, (α i, -(α i * β i)) ≠ (0, y) := by
  by_cases he : ε = 0
  · refine ⟨0, by simp [Equation], ?_⟩
    intro i hp
    have ha : α i = 0 := congrArg Prod.fst hp
    apply ho.resolve_left (not_not.mpr he)
    simpa [he, ha] using hz i
  refine ⟨ε, by unfold Equation; ring, ?_⟩
  intro i hp
  have ha : α i = 0 := congrArg Prod.fst hp
  have hb : -(α i * β i) = ε := congrArg Prod.snd hp
  apply he
  simpa [ha] using hb.symm

theorem generated_field [Nonempty I] (hi : LinearIndependent K (family T u))
    (ht : ∀ i, T * u i = R + α i • u i + β i • T) :
    adjoin K (insert T (Set.range u)) = adjoin K ({T, R} : Set L) := by
  apply le_antisymm
  · let E := adjoin K ({T, R} : Set L)
    have hT : T ∈ E := subset_adjoin K _ (by simp)
    have hR : R ∈ E := subset_adjoin K _ (by simp)
    apply adjoin_le_iff.mpr
    intro z hz
    rcases hz with rfl | ⟨i, rfl⟩
    · exact hT
    rw [recover_column hi ht]
    exact E.div_mem (E.add_mem hR (E.mul_mem (E.algebraMap_mem _) hT))
      (E.sub_mem hT (E.algebraMap_mem _))
  · let E := adjoin K (insert T (Set.range u))
    have hT : T ∈ E := subset_adjoin K _ (by simp)
    obtain ⟨i⟩ := ‹Nonempty I›
    have hu : u i ∈ E := subset_adjoin K _ (Set.mem_insert_of_mem T ⟨i, rfl⟩)
    have he : R = T * u i - α i • u i - β i • T := by rw [ht]; ring
    have hR : R ∈ E := by
      rw [he, Algebra.smul_def, Algebra.smul_def]
      exact E.sub_mem (E.sub_mem (E.mul_mem hT hu) (E.mul_mem (E.algebraMap_mem _) hu))
        (E.mul_mem (E.algebraMap_mem _) hT)
    exact adjoin_le_iff.mpr (Set.insert_subset hT (Set.singleton_subset_iff.mpr hR))

/-- The nonscalar projected products yield a cubic with distinct base-field
points and an extension-field point generating exactly the original field. -/
theorem projected_cubic [Fintype I] (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A) :
    ∃ (R : L) (γ ε δ ζ : K) (p : I ↪ K × K),
      adjoin K (insert T (Set.range u)) = adjoin K ({T, R} : Set L) ∧
      Equation (algebraMap K L γ) (algebraMap K L ε) (algebraMap K L δ)
        (algebraMap K L ζ) T R ∧
      (∀ i, Equation γ ε δ ζ (p i).1 (p i).2) ∧
      (ε ≠ 0 ∨ ζ ≠ 0 → ∃ y : K, Equation γ ε δ ζ 0 y ∧ ∀ i, p i ≠ (0, y)) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨R, α, β, γ, ε, δ, ζ, ht, _, hz, hc, hb⟩ := cubic_from_products hn hi hp
  exact ⟨R, γ, ε, δ, ζ, ⟨_, points_injective hi ht⟩,
    generated_field hi ht, hc, hb, extra_point hz⟩

#print axioms recover_column
#print axioms points_injective
#print axioms extra_point
#print axioms generated_field
#print axioms projected_cubic

end ProjectedCubic
