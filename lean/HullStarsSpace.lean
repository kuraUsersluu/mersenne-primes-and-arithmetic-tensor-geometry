import HullPairSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Two spaces of nearly complementary dimensions

The first space is obtained by multiplying the even-weight subspace
outside two coordinates by the difference of the two columns. The
second consists of linear combinations of the functionals with two
coefficients constrained to vanish.
-/

namespace BinaryHull.Stars

open Module Submodule

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

private def threeTests (a b : Fin n) : (Fin n → K) →ₗ[K] K × K × K where
  toFun v := (v a, v b, ∑ i, v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

private theorem large_kernel (a b : Fin n) :
    n ≤ finrank K (LinearMap.ker (threeTests a b)) + 3 := by
  have h := (threeTests a b).finrank_range_add_finrank_ker
  have ht := finrank_le (LinearMap.range (threeTests a b))
  rw [finrank_prod, finrank_prod, finrank_self] at ht
  rw [Module.finrank_pi, Fintype.card_fin] at h
  omega

variable (X : (Fin n → K) →ₗ[K] L) (U : Submodule K L) (β : Fin n → L →ₗ[K] K)

/-- A lower bound for the space killed by all but two labelings. -/
theorem common_zeros (hX : Function.Injective X)
    (hm : ∀ i j, i ≠ j → column X i * column X j ∈ U)
    (a b e : Fin n) (hab : a ≠ b)
    (hβ : ∀ i, i ≠ b → i ≠ e → ∀ d, d ≠ a → d ≠ b →
      β i (column X a * column X d) - β i (column X b * column X d) =
        (if i = a then -(1 : K) else 0)) :
    ∃ T : Submodule K U, n ≤ finrank K T + 3 ∧
      ∀ i, i ≠ b → i ≠ e → ∀ u ∈ T, β i u.val = 0 := by
  let P := LinearMap.ker (threeTests a b)
  have coord (v : P) : v.val a = 0 ∧ v.val b = 0 ∧ ∑ i, v.val i = 0 := by
    have h : (v.val a, v.val b, ∑ i, v.val i) = (0, 0, 0) := v.property
    simpa only [Prod.mk.injEq] using h
  let m := column X a - column X b
  have hne : m ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh := congrFun (hX he) a
    simp [Pi.single_eq_of_ne hab] at hh
  let g : P →ₗ[K] L := (LinearMap.mulLeft K m).comp (X.domRestrict P)
  have hex (v : P) : g v = ∑ i, v.val i • (m * column X i) := by
    change m * X v.val = _
    rw [column_expansion, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _
  have hmem (v : P) : g v ∈ U := by
    rw [hex]
    apply Submodule.sum_mem
    intro i _
    by_cases hia : i = a
    · rw [hia, (coord v).1, zero_smul]
      exact zero_mem _
    by_cases hib : i = b
    · rw [hib, (coord v).2.1, zero_smul]
      exact zero_mem _
    apply Submodule.smul_mem
    unfold m
    rw [sub_mul]
    exact U.sub_mem (hm _ _ (Ne.symm hia)) (hm _ _ (Ne.symm hib))
  let G := g.codRestrict U hmem
  have hg : Function.Injective G := by
    intro v w he
    have hm' : m * X v.val = m * X w.val := congrArg Subtype.val he
    exact Subtype.ext (hX (mul_left_cancel₀ hne hm'))
  refine ⟨LinearMap.range G, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hg]
    exact large_kernel a b
  intro i hib hie
  rintro _ ⟨v, rfl⟩
  change β i (g v) = 0
  rw [hex, map_sum]
  let c := if i = a then -(1 : K) else 0
  calc
    _ = ∑ d, v.val d * c := by
      apply Finset.sum_congr rfl
      intro d _
      rw [map_smul, smul_eq_mul]
      by_cases hda : d = a
      · rw [hda, (coord v).1, zero_mul, zero_mul]
      by_cases hdb : d = b
      · rw [hdb, (coord v).2.1, zero_mul, zero_mul]
      unfold m
      rw [sub_mul, map_sub, hβ i hib hie d hda hdb]
    _ = 0 := by rw [← Finset.sum_mul, (coord v).2.2, zero_mul]

private def combine (U : Submodule K L) (β : Fin n → L →ₗ[K] K) :
    (Fin n → K) →ₗ[K] Dual K U where
  toFun v := ∑ i, v i • (β i).domRestrict U
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

private theorem combine_apply (v : Fin n → K) (u : U) :
    combine U β v u = ∑ i, v i * β i u.val := by
  simp [combine, LinearMap.sum_apply]

private def twoTests (b e : Fin n) : (Fin n → K) →ₗ[K] K × K where
  toFun v := (v b, v e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A relation supported off the two exceptional indices must be zero.
The resulting subspace of the dual cannot fit in the annihilator. -/
theorem dimension_contradiction [FiniteDimensional K L] (hn : 7 ≤ n)
    (hu : finrank K U = n + 1)
    (hrel : ∀ v : Fin n → K, (∀ u ∈ U, ∑ i, v i * β i u = 0) → ∀ r s, v r = v s)
    (b e : Fin n) (T : Submodule K U) (hT : n ≤ finrank K T + 3)
    (hz : ∀ i, i ≠ b → i ≠ e → ∀ u ∈ T, β i u.val = 0) : False := by
  let Q := LinearMap.ker (twoTests b e)
  have hr : n ≤ finrank K Q + 2 := by
    have h := (twoTests b e).finrank_range_add_finrank_ker
    have ht := finrank_le (LinearMap.range (twoTests b e))
    rw [finrank_prod, finrank_self] at ht
    rw [Module.finrank_pi, Fintype.card_fin] at h
    unfold Q
    omega
  have coord (v : Q) : v.val b = 0 ∧ v.val e = 0 := by
    have h : (v.val b, v.val e) = (0, 0) := v.property
    simpa only [Prod.mk.injEq] using h
  let F := (combine U β).domRestrict Q
  have hf : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    have hsum (u : L) (h : u ∈ U) : ∑ i, v.val i * β i u = 0 := by
      have hzero : combine U β v.val ⟨u, h⟩ = 0 := DFunLike.congr_fun hv ⟨u, h⟩
      rw [combine_apply] at hzero
      exact hzero
    apply Subtype.ext
    funext i
    exact (hrel _ hsum i b).trans (coord v).1
  have hle : LinearMap.range F ≤ T.dualAnnihilator := by
    rintro _ ⟨v, rfl⟩
    rw [mem_dualAnnihilator]
    intro u h
    change combine U β v.val u = 0
    rw [combine_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hib : i = b
    · rw [hib, (coord v).1, zero_mul]
    by_cases hie : i = e
    · rw [hie, (coord v).2, zero_mul]
    rw [hz i hib hie u h, mul_zero]
  have hlow := finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hf] at hlow
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  omega

#print axioms common_zeros
#print axioms dimension_contradiction

end BinaryHull.Stars
