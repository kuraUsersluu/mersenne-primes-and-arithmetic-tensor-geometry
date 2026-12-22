import AnchorSupportBase

/-!
# Multiplication by an element of common support

First set the coordinates on the support to zero. Multiplication by e
then takes the remaining vectors into the orthogonal complement of
the second and third lists and of 1. Passing to the quotient by the
first list bounds the number of further linear conditions.
-/

namespace BinaryAnchor.LocalData

open Module Submodule BinarySubrank ProductSpaces

local notation "K" => ZMod 2
variable {m c : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K} (h : LocalData X Y Z f)
  {e : L} {s : Finset (Fin m)}

include h

private theorem action_mem_cut (hy : e ∈ LinearMap.range Y) (hz : e ∈ LinearMap.range Z)
    (hsy : ∀ i ∉ s, coeff Y e i = 0) (hsz : ∀ i ∉ s, coeff Z e i = 0)
    {u : Fin m → K} (hu : ∀ i ∈ s, u i = 0) :
    e * X u ∈ LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z) := by
  refine ⟨?_, mem_orth.mpr ?_⟩
  · change f (e * X u) = 0
    rw [mul_comm, ← h.swap12.reconstruct hy, h.xy]
  intro b hb
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.mp hb
  have h₁ : f (e * X u * Y v) = 0 := by
    rw [mul_assoc, mul_comm, ← h.cycle.cycle.reconstruct hz, h.tri]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · rw [hu i hi, zero_mul, zero_mul]
    rw [hsz i hi, mul_zero]
  have h₂ : f (e * X u * Z w) = 0 := by
    rw [mul_assoc, mul_comm, ← h.swap12.reconstruct hy, h.swap23.tri]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · rw [hu i hi, zero_mul, zero_mul]
    rw [hsy i hi, mul_zero]
  rw [mul_add, map_add, h₁, h₂, zero_add]

theorem action_rank (hd : finrank K L = 2*m+1+c)
    (hy : e ∈ LinearMap.range Y) (hz : e ∈ LinearMap.range Z)
    (hsy : ∀ i ∉ s, coeff Y e i = 0) (hsz : ∀ i ∉ s, coeff Z e i = 0) :
    ∃ A : Submodule K (Fin m → K),
      m ≤ finrank K A + s.card + (c - (m - finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z))) ∧
      ∀ u ∈ A, (∀ i ∈ s, u i = 0) ∧ e * X u ∈ LinearMap.range X := by
  let r : (Fin m → K) →ₗ[K] (↥s → K) := LinearMap.pi fun i => LinearMap.proj i.val
  let S := LinearMap.ker r
  have hs (u : Fin m → K) (hu : u ∈ S) (i : Fin m) (hi : i ∈ s) : u i = 0 :=
    congrFun (show r u = 0 from hu) ⟨i, hi⟩
  have hS : m ≤ finrank K S + s.card := by
    have hr := r.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_le (LinearMap.range r)
    rw [Module.finrank_pi, Fintype.card_fin] at hr
    rw [Module.finrank_pi, Fintype.card_coe] at hle
    unfold S
    omega
  let P := LinearMap.ker f ⊓ orth f h.one (LinearMap.range Y ⊔ LinearMap.range Z)
  let g := (LinearMap.range X).mkQ.comp ((LinearMap.mulLeft K e).comp X)
  have hg : S.map g ≤ P.map (LinearMap.range X).mkQ := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨e * X u, h.action_mem_cut hy hz hsy hsz (hs u hu), rfl⟩
  refine ⟨S ⊓ LinearMap.ker g, ?_, ?_⟩
  · have hU : LinearMap.range X ≤ P := le_sup_left.trans h.range_cut_general
    have hP := dimension_map_kernel (LinearMap.range X).mkQ P
    rw [Submodule.ker_mkQ, inf_eq_right.mpr hU, h.rank] at hP
    have hbound : finrank K P ≤ finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) + c :=
      h.cut_rank_general hd
    have hG := dimension_map_kernel g S
    have hi := finrank_mono hg
    have hle := finrank_mono (show LinearMap.range Y ⊓ LinearMap.range Z ≤
      LinearMap.range Y from inf_le_left)
    rw [h.swap12.rank] at hle
    omega
  intro u hu
  refine ⟨hs u hu.1, ?_⟩
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range X)).mp hu.2

#print axioms action_rank

end BinaryAnchor.LocalData
