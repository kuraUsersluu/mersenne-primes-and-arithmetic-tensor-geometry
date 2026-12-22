import HullPlaneForm

/-!
# Each row spans the plane

A vector orthogonal to one row is orthogonal to the corresponding
column times every input vanishing in that coordinate. The omitted row
contributes nothing, and the two rows together generate the kernel.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

variable (hn : 7 ≤ n) [FiniteDimensional K L] (hd : finrank K L = 2 * n + 1)

variable (M : L →ₗ[K] K)
  (hm : ∀ (i : Fin n) (w : L), M (column X i * w) = D w i)

include h hm

omit [FiniteDimensional K L] in
private theorem omitted_product (j : Fin n) (w : plane X D j) (a : L)
    (ha : a ∈ LinearMap.range X) :
    M ((column X j)⁻¹ * w.val * (column X j * a)) = 0 := by
  rw [show (column X j)⁻¹ * w.val * (column X j * a) =
      ((column X j)⁻¹ * column X j) * (a * w.val) by ring,
    inv_mul_cancel₀ (column_ne_zero X D h j), one_mul]
  exact input_orthogonal X D M hm ha (plane_le_kernel X D j w.property)

include hn hd

theorem row_spans (j : Fin n) (k : {i : Fin n // i ≠ j}) (w : plane X D j)
    (hw : ∀ i : {i : Fin n // i ≠ j}, i ≠ k → form X D M j w (entry X D h j k i) = 0) :
    w = 0 := by
  have hp (i : Fin n) (hik : i ≠ k.val) :
      M ((column X j)⁻¹ * w.val * (column X k * column X i)) = 0 := by
    by_cases hij : i = j
    · subst i
      rw [mul_comm (column X k.val)]
      exact omitted_product X D h M hm j w _ ⟨_, rfl⟩
    rw [← pair_entry X D h M hm j w hik.symm]
    exact hw ⟨i, hij⟩ (fun he => hik (congrArg Subtype.val he))
  have ho : ∀ v ∈ LinearMap.ker D, M ((column X j)⁻¹ * w.val * v) = 0 := by
    intro v hv
    obtain ⟨u, t, hu, _, rfl⟩ := kernel_expression X D h hn hd k.property hv
    rw [mul_add, map_add, omitted_product X D h M hm j w (X t) ⟨t, rfl⟩, add_zero,
      column_expansion X u, Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hik : i = k.val
    · subst i
      simp [hu]
    rw [mul_smul_comm, mul_smul_comm, map_smul, hp i hik, smul_zero]
  have ht := (orthogonal_iff X D h hn hd M hm).mp ho
  have hr : w.val ∈ rowSpace X D j := by
    refine ⟨⟨_, ht, ?_⟩, plane_le_kernel X D j w.property⟩
    change column X j * ((column X j)⁻¹ * w.val) = w.val
    rw [mul_inv_cancel_left₀ (column_ne_zero X D h j)]
  have hz := (cut_eq_zero _ _).mpr hr
  rw [plane_fixed X D w.property] at hz
  exact Subtype.ext hz

#print axioms row_spans

end BinaryHull.Plane
