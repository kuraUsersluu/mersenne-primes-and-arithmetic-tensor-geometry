import AnchorLocalShort
import AnchorLocalDiagonal

/-!
# At most one minimal intersection at a fixed index

Two minimal intersections would give a nonzero common element e,
supported on two columns in all three lists. Write S for the span of
these two columns in X. The other columns lie in the inverse image of S
under multiplication by either e or e − 1. Restricted to X, these inverse
images have dimensions at most one and two respectively. The strict
inequality for the first follows from e ∈ S and 1 ∉ X.
-/

namespace BinaryAnchor

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}

open ProductSpaces

namespace LocalData

variable (h : LocalData X Y Z f)

variable [FiniteDimensional K L]

private theorem dimension_bound (U S : Submodule K L) {e : L}
    (h1 : (1 : L) ∉ U) (he : e ≠ 0) (he1 : e ≠ 1) (hes : e ∈ S) (hs : finrank K S ≤ 2)
    (hle : U ≤ S ⊔ (U ⊓ S.comap (LinearMap.mulLeft K e)) ⊔
      (U ⊓ S.comap (LinearMap.mulLeft K (e - 1)))) :
    finrank K U ≤ 5 := by
  let A := U ⊓ S.comap (LinearMap.mulLeft K e)
  let C := U ⊓ S.comap (LinearMap.mulLeft K (e - 1))
  have ha : A.map (LinearMap.mulLeft K e) < S := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ha.2
    intro hge
    obtain ⟨a, ha, hae⟩ := hge hes
    have heq : a = 1 := mul_left_cancel₀ he
      ((show e * a = e from hae).trans (mul_one e).symm)
    exact h1 (heq ▸ (show a ∈ U from ha.1))
  have hc : C.map (LinearMap.mulLeft K (e - 1)) ≤ S := by
    rintro _ ⟨c, hc, rfl⟩
    exact hc.2
  have har := finrank_lt_finrank_of_lt ha
  have hcr := finrank_mono hc
  rw [translate_dim _ he] at har
  rw [translate_dim _ (sub_ne_zero.mpr he1)] at hcr
  have hu : finrank K U ≤ finrank K ↥(S ⊔ A ⊔ C) := finrank_mono hle
  have hs₁ := finrank_sup_add_finrank_inf_eq S A
  have hs₂ := finrank_sup_add_finrank_inf_eq (S ⊔ A) C
  omega

variable (hm : 6 ≤ m) (hd : finrank K L = 2 * m + 3)

include h hm hd

theorem two_minimal (hyz : finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) = m - 2)
    (hxy : finrank K ↥(LinearMap.range X ⊓ LinearMap.range Y) = m - 2) : False := by
  classical
  obtain ⟨p, q, hpq, e, he, hx, hy, hz, hs⟩ := h.short_common hm hd hyz
  let U := LinearMap.range X
  let S := span K {axis X p, axis X q}
  have h1 : (1 : L) ∉ U := by
    rintro ⟨u, hu⟩
    exact one_ne_zero (h.one.symm.trans (hu ▸ h.x0 u))
  have he1 : e ≠ 1 := fun h' => h1 (h' ▸ hx)
  have hes : e ∈ S := h.supported_pair hx (fun i hip hiq => (hs i hip hiq).1)
  have hr : finrank K S ≤ 2 := by
    have hne : axis X p ≠ axis X q := by
      intro heq
      have hc := congrFun (h.injective heq) p
      simp [Pi.single_eq_of_ne hpq] at hc
    have hu := finrank_span_finset_le_card (R := K) ({axis X p, axis X q} : Finset L)
    rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton, Finset.card_pair hne] at hu
    exact hu
  have hlow : finrank K U ≤ 5 := by
    refine dimension_bound U S h1 he he1 hes hr ?_
    rintro _ ⟨u, rfl⟩
    rw [axis_expansion]
    refine Submodule.sum_mem _ fun i _ => smul_mem _ _ ?_
    by_cases hip : i = p
    · subst i
      exact mem_sup_left (mem_sup_left (subset_span (by simp)))
    by_cases hiq : i = q
    · subst i
      exact mem_sup_left (mem_sup_left (subset_span (by simp)))
    obtain ⟨a, ha⟩ := h.diagonal_mod_pair hm hd hyz hxy hx hy hz hs hip hiq
    rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · rw [zero_smul, sub_zero] at ha
      exact mem_sup_left (mem_sup_right ⟨⟨_, rfl⟩, ha⟩)
    rw [one_smul] at ha
    refine mem_sup_right ⟨⟨_, rfl⟩, ?_⟩
    change (e - 1) * axis X i ∈ S
    rw [sub_mul, one_mul]
    exact ha
  have hU : finrank K U = m := h.rank
  omega

#print axioms two_minimal

end LocalData

end BinaryAnchor
