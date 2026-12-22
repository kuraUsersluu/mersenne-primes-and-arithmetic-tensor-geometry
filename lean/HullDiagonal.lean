import HullPairMixed
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Squared basis elements modulo the mixed products

On writing X for a linear map, the i-th column is X applied to the i-th
coordinate vector. Independence of the squares in L/U is exactly the
existence of a single linear decoder on field elements, with no prior
assumption of injectivity of X.
-/

namespace BinaryHull

open Module Submodule Finset
local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L)

theorem modulo_mixed (u v : Fin n → K) :
    (mixedSpace X).mkQ (X u * X v) =
      ∑ i, (u*v) i • (mixedSpace X).mkQ (column X i ^ 2) := by
  rw [column_expansion X u,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,map_smul,Pi.mul_apply,mul_smul]
  have hv : (v - v i • (Pi.single i 1 : Fin n → K)) i = 0 := by simp
  have hzero := column_mul_mem_mixed X hv
  rw [map_sub,map_smul,mul_sub,mul_smul_comm] at hzero
  have he := (Submodule.Quotient.eq (mixedSpace X)).mpr hzero
  have he' : (mixedSpace X).mkQ (column X i * X v) =
      (mixedSpace X).mkQ (v i • (column X i * column X i)) := he
  rw [he',map_smul,sq]

theorem independent_iff :
    LinearIndependent K (fun i => (mixedSpace X).mkQ (column X i ^ 2)) ↔
      ∃ D : L →ₗ[K] (Fin n → K), ∀ u v, D (X u * X v) = u*v := by
  let F := Fintype.linearCombination K (fun i => (mixedSpace X).mkQ (column X i ^ 2))
  have hf : ∀ u v, (mixedSpace X).mkQ (X u * X v) = F (u*v) :=
    fun u v => modulo_mixed X u v
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    have hinj : Function.Injective F := by
      apply (injective_iff_map_eq_zero F).mpr
      intro u hu
      exact funext (h u hu)
    refine ⟨F.leftInverse.comp (mixedSpace X).mkQ,?_⟩
    intro u v
    rw [LinearMap.comp_apply,hf]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) _
  rintro ⟨D,h⟩ g hg
  have hz : (mixedSpace X).mkQ (X g * X 1) = 0 := by
    rw [hf,mul_one]
    exact hg
  have hu : X g * X 1 ∈ mixedSpace X := by
    rwa [← Submodule.Quotient.mk_eq_zero]
  have he : D (X g * X 1) = 0 := mixed_le_kernel X D h hu
  rw [h,mul_one] at he
  exact fun i => congrFun he i

#print axioms modulo_mixed
#print axioms independent_iff

end BinaryHull
