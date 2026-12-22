import HullPair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orthogonality for the common functional

Multiplication followed by a nonzero functional pairs a field with its
dual. The common functional pairs each input column with the corresponding
output coordinate, identifying the input as the orthogonal complement
of the output kernel.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

variable (hn : 7 ≤ n) (hd : finrank K L = 2 * n + 1)

variable (M : L →ₗ[K] K)
  (hm : ∀ (i : Fin n) (w : L), M (column X i * w) = D w i)

private def pairing : L →ₗ[K] Dual K L where
  toFun u := M.comp (LinearMap.mul K L u)
  map_add' u v := by
    ext w
    change M ((u + v) * w) = M (u * w) + M (v * w)
    rw [add_mul, map_add]
  map_smul' a v := by
    ext w
    change M ((a • v) * w) = a • M (v * w)
    rw [smul_mul_assoc, map_smul]

include h hn hm in
private theorem pairing_injective : Function.Injective (pairing M) := by
  let i : Fin n := ⟨0, by omega⟩
  let t := column X i * (column X i * X 1)
  have ht : M t = 1 := by
    unfold t
    rw [hm, column_output X D h]
    simp
  apply (injective_iff_map_eq_zero (pairing M)).mpr
  intro u hu
  by_contra hne
  have he : M (u * (u⁻¹ * t)) = 0 := DFunLike.congr_fun hu (u⁻¹ * t)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, ht] at he
  exact one_ne_zero he

include hm in
theorem input_orthogonal {a v : L} (ha : a ∈ LinearMap.range X) (hv : v ∈ LinearMap.ker D) :
    M (a * v) = 0 := by
  obtain ⟨u, rfl⟩ := ha
  rw [column_expansion X u, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, map_smul, hm, show D v = 0 from hv]
  simp

variable [FiniteDimensional K L]

include h hn hd hm in
theorem orthogonal_iff {a : L} :
    (∀ v ∈ LinearMap.ker D, M (a * v) = 0) ↔ a ∈ LinearMap.range X := by
  have hi := pairing_injective X D h hn M hm
  have hle : (LinearMap.range X).map (pairing M) ≤ (LinearMap.ker D).dualAnnihilator := by
    rintro _ ⟨b, hb, rfl⟩
    rw [mem_dualAnnihilator]
    exact fun _ hv => input_orthogonal X D M hm hb hv
  have he : (LinearMap.range X).map (pairing M) = (LinearMap.ker D).dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [← (equivMapOfInjective _ hi (LinearMap.range X)).finrank_eq, input_rank X D h]
    have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker D)
    rw [kernel_rank X D h hn hd, hd] at hr
    omega
  constructor
  · intro ha
    have hp : pairing M a ∈ (LinearMap.ker D).dualAnnihilator := by
      rw [mem_dualAnnihilator]
      exact ha
    rw [← he] at hp
    obtain ⟨b, hb, hba⟩ := hp
    rwa [← hi hba]
  exact fun ha _ hv => input_orthogonal X D M hm ha hv

#print axioms input_orthogonal
#print axioms orthogonal_iff

end BinaryHull.Plane
