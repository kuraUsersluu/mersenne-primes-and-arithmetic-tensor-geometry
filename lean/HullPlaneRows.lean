import HullPairSpace

/-!
# Separation of two rows

The translates by xₛ − xₜ and by xⱼ span at least three more dimensions
than xⱼX alone. Some product (xₛ − xₜ)xᵢ with i distinct from s and t
must therefore lie outside xⱼX. The product (xₛ − xₜ)xⱼ lies in xⱼX.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

include h

private theorem difference_ne (j : Fin n) {s t : Fin n} (hst : s ≠ t) :
    column X s - column X t ≠ column X j := by
  intro he
  have hd := congrArg (fun a => D (a * X 1)) he
  change D ((column X s - column X t) * X 1) = D (column X j * X 1) at hd
  rw [sub_mul, map_sub, column_output X D h, column_output X D h, column_output X D h] at hd
  by_cases hs : s = j
  · subst j
    have ht := congrFun hd t
    simp [Pi.single_eq_of_ne hst.symm] at ht
  have hv := congrFun hd s
  simp [Pi.single_eq_of_ne hst, Pi.single_eq_of_ne hs] at hv

variable [FiniteDimensional K L]

theorem distinguish (hn : 7 ≤ n) (j : Fin n) {s t : Fin n} (hst : s ≠ t) :
    ∃ i, i ≠ s ∧ i ≠ t ∧ (column X s - column X t) * column X i ∉
      (LinearMap.range X).map (LinearMap.mulLeft K (column X j)) := by
  classical
  let a := column X s - column X t
  let T := (LinearMap.range X).map (LinearMap.mulLeft K (column X j))
  let S := span K {a * column X s, a * column X t}
  have ha : a ≠ 0 := sub_ne_zero.mpr (column_ne X D h hst)
  have hb := column_ne_zero X D h j
  have hl := pair_sum_bound X D h hn ha hb (difference_ne X D h j hst)
  have ht : finrank K T = n := by
    unfold T
    rw [translate_dim _ hb, input_rank X D h]
  have hs : finrank K S ≤ 2 := by
    have hr := finrank_span_finset_le_card (R := K) ({a * column X s, a * column X t} : Finset L)
    have he : a * column X s ≠ a * column X t := fun he =>
      column_ne X D h hst (mul_left_cancel₀ ha he)
    rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton, Finset.card_pair he] at hr
    exact hr
  by_contra hnone
  have hi (i : Fin n) : a * column X i ∈ T ⊔ S := by
    by_cases his : i = s
    · subst i
      exact mem_sup_right (subset_span (by simp))
    by_cases hit : i = t
    · subst i
      exact mem_sup_right (subset_span (by simp))
    exact mem_sup_left (Classical.byContradiction fun he => hnone ⟨i, his, hit, he⟩)
  have hle : (LinearMap.range X).map (LinearMap.mulLeft K a) ⊔ T ≤ T ⊔ S := by
    refine sup_le ?_ le_sup_left
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    change a * X u ∈ T ⊔ S
    rw [column_expansion X u, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm]
    exact smul_mem _ _ (hi i)
  have hlow := le_trans hl (finrank_mono hle)
  have hrank := finrank_sup_add_finrank_inf_eq T S
  omega

#print axioms distinguish

end BinaryHull.Plane
