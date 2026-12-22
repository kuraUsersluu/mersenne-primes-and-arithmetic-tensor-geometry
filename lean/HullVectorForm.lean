import HullVectorCubic

/-!
# Pairing with values in the quotient by the cubic space

The expression uv/xⱼ modulo XU is unchanged when a multiple of xⱼ
from the j-th row is added to either input. We use representatives
of the projected plane as inputs and take the values in L/(XU).
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- Symmetric quotient-valued pairing on the projected product kernel. -/
noncomputable def vectorForm (j : Fin n) :
    productPlane X D j →ₗ[K] productPlane X D j →ₗ[K] (L ⧸ cubicSpace X D) where
  toFun u := ((cubicSpace X D).mkQ.comp
    (LinearMap.mul K L ((column X j)⁻¹ * u.val))).domRestrict (productPlane X D j)
  map_add' u v := by
    ext w
    change (cubicSpace X D).mkQ ((column X j)⁻¹ * (u.val + v.val) * w.val) =
      (cubicSpace X D).mkQ ((column X j)⁻¹ * u.val * w.val) +
      (cubicSpace X D).mkQ ((column X j)⁻¹ * v.val * w.val)
    rw [mul_add, add_mul, map_add]
  map_smul' a v := by
    ext w
    change (cubicSpace X D).mkQ ((column X j)⁻¹ * (a • v.val) * w.val) =
      a • (cubicSpace X D).mkQ ((column X j)⁻¹ * v.val * w.val)
    rw [mul_smul_comm, smul_mul_assoc, map_smul]

theorem vector_apply (j : Fin n) (u v : productPlane X D j) :
    vectorForm X D j u v = (cubicSpace X D).mkQ ((column X j)⁻¹ * u.val * v.val) := rfl

theorem vector_symmetric (j : Fin n) (u v : productPlane X D j) :
    vectorForm X D j u v = vectorForm X D j v u := by
  rw [vector_apply, vector_apply, mul_right_comm]

include h

theorem vector_cut (j : Fin n) {u : L} (hu : u ∈ productKernel X D) (v : L) :
    (cubicSpace X D).mkQ ((column X j)⁻¹ * u * cut (rowSpace X D j) v) =
      (cubicSpace X D).mkQ ((column X j)⁻¹ * u * v) := by
  have hz : (column X j)⁻¹ * u * (v - cut (rowSpace X D j) v) ∈ cubicSpace X D := by
    obtain ⟨a, ha, he⟩ := (sub_cut_mem (rowSpace X D j) v).1
    change column X j * a = _ at he
    rw [← he, mul_right_comm, inv_mul_cancel_left₀ (column_ne_zero X D h j)]
    exact mul_mem_mul ha hu
  have he : (cubicSpace X D).mkQ ((column X j)⁻¹ * u * (v - cut (rowSpace X D j) v)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hz
  rw [mul_sub, map_sub, sub_eq_zero] at he
  exact he.symm

theorem vector_entries (j : Fin n) {k i m l : Fin n} (hki : k ≠ i) (hml : m ≠ l) :
    vectorForm X D j (productEntry X D h j k i) (productEntry X D h j m l) =
      (cubicSpace X D).mkQ ((column X j)⁻¹ * (column X k * column X i) *
        (column X m * column X l)) := by
  rw [vector_apply, product_entry_val X D h j hml,
    vector_cut X D h j (product_plane_le X D j (productEntry X D h j k i).property),
    product_entry_val X D h j hki, mul_right_comm,
    vector_cut X D h j (mixed_product_mem X D h hml), mul_right_comm]

theorem vector_four (j : Fin n) {k i m l : Fin n} (hki : k ≠ i) (hkm : k ≠ m)
    (hil : i ≠ l) (hml : m ≠ l) :
    vectorForm X D j (productEntry X D h j k i) (productEntry X D h j m l) =
      vectorForm X D j (productEntry X D h j k m) (productEntry X D h j i l) := by
  rw [vector_entries X D h j hki hml, vector_entries X D h j hkm hil]
  congr 1
  ring

#print axioms vector_apply
#print axioms vector_symmetric
#print axioms vector_cut
#print axioms vector_entries
#print axioms vector_four

end BinaryHull.Plane
