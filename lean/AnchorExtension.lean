import HullFixed
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Extending seven pairs in degree eighteen

A decoder for eight products leaves just one dimension modulo a
nine-dimensional space of mixed products. The rank data for the 127
linear maps in the last theorem are explicit hypotheses.
-/

namespace BinarySubrank

open Module Submodule ProductSpaces
local notation "K" => ZMod 2

theorem extension_row_count :
    Nat.card {r : (Fin 7 → K) →ₗ[K] K // r ≠ 0} = 127 := by
  classical
  letI : Finite ((Fin 7 → K) →ₗ[K] K) :=
    Finite.of_injective (fun r : (Fin 7 → K) →ₗ[K] K => (r : (Fin 7 → K) → K))
      DFunLike.coe_injective
  letI := Fintype.ofFinite ((Fin 7 → K) →ₗ[K] K)
  have h : finrank K ((Fin 7 → K) →ₗ[K] K) = 7 :=
    Subspace.dual_finrank_eq.trans BinaryHull.coordinate_rank
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun r : (Fin 7 → K) →ₗ[K] K => r = 0)]
  rw [Module.card_eq_pow_finrank («K» := K), ZMod.card, h]
  rw [Fintype.card_subtype_eq]
  rfl

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {X Y : (Fin 7 → K) →ₗ[K] L} {U : Submodule K L}
  {D : L →ₗ[K] (Fin 8 → K)} {t s : L}

theorem extension_row (hd : finrank K L = 18) (hu : finrank K U = 9)
    (hsurj : Function.Surjective D) (hU : U ≤ LinearMap.ker D)
    (ht : ∀ b, D (t * Y b) = 0) (hs : ∀ b, D (X b * s) = 0) (hne : D (t*s) ≠ 0) :
    ∃ r : (Fin 7 → K) →ₗ[K] K, r ≠ 0 ∧ (∀ b, r b = 0 → t * Y b ∈ U) ∧
      t ∉ LinearMap.range X := by
  have hout : t ∉ LinearMap.range X := by
    rintro ⟨b, rfl⟩
    exact hne (hs b)
  let P := (LinearMap.ker D).map U.mkQ
  have hp : finrank K P = 1 := by
    have hk := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, BinaryHull.coordinate_rank, hd] at hk
    have hr := dimension_map_kernel U.mkQ (LinearMap.ker D)
    rw [ker_mkQ, inf_eq_right.mpr hU, hu] at hr
    unfold P
    omega
  let g := U.mkQ.comp ((LinearMap.mulLeft K t).comp Y)
  have hg (b) : g b ∈ P := ⟨t * Y b, ht b, rfl⟩
  let e : P ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by rw [hp, finrank_self])
  let f := e.toLinearMap.comp (g.codRestrict P hg)
  have hf (b) (hb : f b = 0) : t * Y b ∈ U := by
    have hz : g.codRestrict P hg b = 0 := e.injective (hb.trans (map_zero e).symm)
    exact (Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val hz)
  by_cases h : f = 0
  · refine ⟨LinearMap.proj 0, ?_, fun b _ => hf b (by rw [h]; rfl), hout⟩
    intro he
    exact one_ne_zero (DFunLike.congr_fun he (1 : Fin 7 → K))
  exact ⟨f, h, hf, hout⟩

theorem no_extension_of_kernels (hd : finrank K L = 18) (hu : finrank K U = 9)
    (hsurj : Function.Surjective D) (hU : U ≤ LinearMap.ker D)
    (ht : ∀ b, D (t * Y b) = 0) (hs : ∀ b, D (X b * s) = 0) (hne : D (t*s) ≠ 0)
    (hcheck : ∀ r : (Fin 7 → K) →ₗ[K] K, r ≠ 0 →
      ∀ v : L, (∀ b, r b = 0 → v * Y b ∈ U) → v ∈ LinearMap.range X) : False := by
  obtain ⟨r, hr, h, hout⟩ := extension_row hd hu hsurj hU ht hs hne
  exact hout (hcheck r hr t h)

/-- The six products associated with a nonzero row and a pivot p. -/
noncomputable def extensionTest (Y : (Fin 7 → K) →ₗ[K] L) (U : Submodule K L)
    (r : (Fin 7 → K) →ₗ[K] K) (p : Fin 7) :
    L →ₗ[K] ({j : Fin 7 // j ≠ p} → L ⧸ U) :=
  LinearMap.pi fun j => U.mkQ.comp (LinearMap.mulRight K
    (Y (Pi.single j.val 1 + r (Pi.single j.val 1) • (Pi.single p 1 : Fin 7 → K))))

/-- For a row supported on p the mixed products put X(e_p) in the kernel.
The rank hypotheses are the entries to be checked by elimination. -/
theorem no_extension_of_ranks (hd : finrank K L = 18) (hu : finrank K U = 9)
    (hsurj : Function.Surjective D) (hU : U ≤ LinearMap.ker D)
    (ht : ∀ b, D (t * Y b) = 0) (hs : ∀ b, D (X b * s) = 0) (hne : D (t*s) ≠ 0)
    (hx : ∀ i : Fin 7, X (Pi.single i 1) ≠ 0)
    (hmix : ∀ i j : Fin 7, i ≠ j → X (Pi.single i 1) * Y (Pi.single j 1) ∈ U)
    (hcheck : ∀ r : (Fin 7 → K) →ₗ[K] K, r ≠ 0 → ∃ p : Fin 7, r (Pi.single p 1) = 1 ∧
      (finrank K (LinearMap.range (extensionTest Y U r p)) = 18 ∨
       finrank K (LinearMap.range (extensionTest Y U r p)) = 17 ∧
       ∀ j : Fin 7, j ≠ p → r (Pi.single j 1) = 0)) : False := by
  apply no_extension_of_kernels hd hu hsurj hU ht hs hne
  intro r hr v hv
  obtain ⟨p, hp, htable⟩ := hcheck r hr
  let T := extensionTest Y U r p
  have hvT : v ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    funext j
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    apply hv
    change r (Pi.single j.val 1 + r (Pi.single j.val 1) • (Pi.single p 1 : Fin 7 → K)) = 0
    rw [map_add, map_smul, hp, smul_eq_mul, mul_one]
    exact (show ∀ a : K, a + a = 0 by decide) _
  have hrank := T.finrank_range_add_finrank_ker
  rw [hd] at hrank
  rcases htable with h18 | ⟨h17, hz⟩
  · change finrank K (LinearMap.range T) = 18 at h18
    have hker : (⊥ : Submodule K L) = LinearMap.ker T :=
      Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)
    rw [← hker, Submodule.mem_bot] at hvT
    rw [hvT]
    exact zero_mem _
  change finrank K (LinearMap.range T) = 17 at h17
  have hpT : X (Pi.single p 1) ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    funext j
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    change X (Pi.single p 1) * Y (Pi.single j.val 1 +
      r (Pi.single j.val 1) • (Pi.single p 1 : Fin 7 → K)) ∈ U
    rw [hz j.val j.property, zero_smul, add_zero]
    exact hmix p j.val j.property.symm
  have hker : span K {X (Pi.single p 1)} = LinearMap.ker T :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hpT)
      (by rw [finrank_span_singleton (hx p)]; omega)
  rw [← hker] at hvT
  exact ((span_singleton_le_iff_mem _ (LinearMap.range X)).mpr ⟨_, rfl⟩) hvT

#print axioms no_extension_of_ranks
#print axioms extension_row_count
#print axioms extension_row
#print axioms no_extension_of_kernels

end BinarySubrank
