import BinaryLists
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Annihilators in the even-dimensional problem

The annihilator of the first list, including 1, has dimension |J|+1.
The elements perpendicular to this annihilator and to 1 are exactly
the span of the remaining first columns.
-/

namespace BinarySubrank

open Module Submodule Finset

variable {K L J : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

noncomputable def duality (φ : L →ₗ[K] K) (hone : φ 1 = 1) :
    L ≃ₗ[K] Dual K L := by
  let f : L →ₗ[K] Dual K L := {
    toFun := fun u => φ.comp (LinearMap.mul K L u)
    map_add' := by
      intro u v
      ext w
      change φ ((u + v) * w) = φ (u*w) + φ (v*w)
      rw [add_mul,map_add]
    map_smul' := by
      intro a v
      ext w
      change φ ((a • v) * w) = a • φ (v*w)
      rw [smul_mul_assoc,map_smul] }
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro u hu
    by_contra hn
    have he : φ (u * u⁻¹) = 0 := DFunLike.congr_fun hu u⁻¹
    rw [mul_inv_cancel₀ hn,hone] at he
    exact one_ne_zero he
  exact LinearEquiv.ofBijective f ⟨hin,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hin⟩

theorem duality_apply (φ : L →ₗ[K] K) (hone : φ 1 = 1) (v w : L) :
    duality φ hone v w = φ (v*w) := rfl

noncomputable def orth (φ : L →ₗ[K] K) (hone : φ 1 = 1) (S : Submodule K L) :
    Submodule K L := S.dualAnnihilator.comap (duality φ hone).toLinearMap

theorem mem_orth {φ : L →ₗ[K] K} {hone : φ 1 = 1} {S : Submodule K L} {u : L} :
    u ∈ orth φ hone S ↔ ∀ v ∈ S, φ (u*v) = 0 := by
  rw [orth,mem_comap,mem_dualAnnihilator]
  rfl

theorem dim_orth (φ : L →ₗ[K] K) (hone : φ 1 = 1) (S : Submodule K L) :
    finrank K S + finrank K (orth φ hone S) = finrank K L := by
  rw [orth,comap_equiv_eq_map_symm,← (equivMapOfInjective _
    (duality φ hone).symm.injective S.dualAnnihilator).finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq S

namespace Lists

variable {φ : L →ₗ[K] K} {x y z : J → L} [Fintype J] [DecidableEq J]
  (h : Lists φ x y z)

private def padded (K : Type) [Field K] [Algebra K L] (x : J → L) :=
  span K (Set.range (fun i : Option J => i.elim (1 : L) x))

include h

omit [Fintype J] in
private theorem perp_eq : perp φ x = orth φ h.one (padded K x) := by
  ext u
  rw [mem_orth,mem_perp]
  constructor
  · rintro ⟨h₁,h₂⟩ v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      cases i with
      | none => simpa using h₁
      | some i => exact h₂ i
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add,map_add,ha,hb,zero_add]
    | smul _ _ _ ha => rw [mul_smul_comm,map_smul,ha,smul_zero]
  · intro hu
    have h₁ : (1 : L) ∈ padded K x := subset_span (Set.mem_range_self none)
    exact ⟨by simpa using hu 1 h₁, fun i =>
      hu (x i) (subset_span (Set.mem_range_self (some i)))⟩

omit [FiniteDimensional K L] in
private theorem padded_dim : finrank K (padded K x) = Fintype.card J + 1 := by
  rw [padded,finrank_span_eq_card h.independent,Fintype.card_option]

variable (hd : finrank K L = 2*Fintype.card J+2)
include hd

theorem perp_dim : finrank K (perp φ x) = Fintype.card J + 1 := by
  rw [h.perp_eq]
  have he := dim_orth φ h.one (padded K x)
  rw [h.padded_dim] at he
  omega

theorem annihilator (u : L) (hu : u ∈ perp φ x)
    (hv : ∀ v ∈ perp φ x, φ (u*v) = 0) : u ∈ space K x := by
  have hl : padded K x ≤ orth φ h.one (perp φ x) := by
    intro a ha
    apply mem_orth.mpr
    intro b hb
    rw [mul_comm]
    rw [h.perp_eq] at hb
    exact mem_orth.mp hb a ha
  have he := dim_orth φ h.one (perp φ x)
  rw [h.perp_dim hd] at he
  have heq := Submodule.eq_of_le_of_finrank_eq hl (by rw [h.padded_dim]; omega)
  have hm : u ∈ padded K x := heq.symm ▸ (mem_orth.mpr hv : u ∈ orth φ h.one (perp φ x))
  have hp : u - φ u • (1 : L) ∈ space K x := by
    clear hu hv
    induction hm using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      cases i with
      | none => simp [h.one]
      | some i => simpa [h.x0] using in_space K x i
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,add_smul,add_sub_add_comm]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul,smul_assoc,← smul_sub]
      exact Submodule.smul_mem _ _ ha
  rwa [hu.1,zero_smul,sub_zero] at hp

end Lists

#print axioms dim_orth
#print axioms Lists.perp_dim
#print axioms Lists.annihilator

section Binary

variable {R : Type} [Field R] [Algebra (ZMod 2) R] [FiniteDimensional (ZMod 2) R]

/-- The complement of a binary hyperplane consists of a single coset. -/
theorem codim_one {V W : Submodule (ZMod 2) R} (hle : V ≤ W)
    (hd : finrank (ZMod 2) W = finrank (ZMod 2) V + 1)
    {a b : R} (ha : a ∈ W) (hna : a ∉ V) (hb : b ∈ W) :
    b ∈ V ∨ b - a ∈ V := by
  let U := V ⊔ span (ZMod 2) {a}
  have hv : V ≤ U := le_sup_left
  have hU : U ≤ W := sup_le hle ((span_singleton_le_iff_mem a W).mpr ha)
  have hh : finrank (ZMod 2) V < finrank (ZMod 2) U := by
    by_contra! he
    have he' := Submodule.eq_of_le_of_finrank_le hv he
    apply hna
    rw [he']
    exact mem_sup_right (mem_span_singleton_self _)
  have hm : b ∈ U := by
    rw [Submodule.eq_of_le_of_finrank_le hU (by omega)]
    exact hb
  obtain ⟨v,hv',w,hw,rfl⟩ := mem_sup.mp hm
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
  · left
    simpa using hv'
  · right
    simpa using hv'

#print axioms codim_one

end Binary

end BinarySubrank
