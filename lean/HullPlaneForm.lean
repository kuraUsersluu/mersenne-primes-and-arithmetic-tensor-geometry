import HullPlaneProjection

/-!
# Pairing of projected column products

The bilinear form before projection is M(uv/xⱼ). The j-th row space
can be subtracted from either input in the kernel without changing its
value. This gives the four-index relation on the projected products.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

variable (M : L →ₗ[K] K)
  (hm : ∀ (i : Fin n) (w : L), M (column X i * w) = D w i)

/-- The bilinear form on representatives of the quotient. -/
noncomputable def form (j : Fin n) :
    plane X D j →ₗ[K] plane X D j →ₗ[K] K where
  toFun u := (M.comp (LinearMap.mul K L ((column X j)⁻¹ * u.val))).domRestrict (plane X D j)
  map_add' u v := by
    ext w
    change M ((column X j)⁻¹ * (u.val + v.val) * w.val) =
      M ((column X j)⁻¹ * u.val * w.val) + M ((column X j)⁻¹ * v.val * w.val)
    rw [mul_add, add_mul, map_add]
  map_smul' a v := by
    ext w
    change M ((column X j)⁻¹ * (a • v.val) * w.val) =
      a • M ((column X j)⁻¹ * v.val * w.val)
    rw [mul_smul_comm, smul_mul_assoc, map_smul]

theorem form_apply (j : Fin n) (u v : plane X D j) :
    form X D M j u v = M ((column X j)⁻¹ * u.val * v.val) := rfl

theorem form_symmetric (j : Fin n) (u v : plane X D j) :
    form X D M j u v = form X D M j v u := by
  rw [form_apply, form_apply, mul_right_comm]

include h in
theorem product_mem {k i : Fin n} (hki : k ≠ i) :
    column X k * column X i ∈ LinearMap.ker D :=
  mixed_le_kernel X D h (subset_span ⟨k, i, hki, rfl⟩)

/-- The diagonal is unused and set equal to zero. -/
noncomputable def entry (j k i : Fin n) : plane X D j :=
  if hki : k = i then 0 else
    ⟨cut (rowSpace X D j) (column X k * column X i), ⟨_, product_mem X D h hki, rfl⟩⟩

include h

theorem entry_val (j : Fin n) {k i : Fin n} (hki : k ≠ i) :
    (entry X D h j k i).val = cut (rowSpace X D j) (column X k * column X i) := by
  simp only [entry, dif_neg hki]

theorem entry_symmetric (j k i : Fin n) :
    entry X D h j k i = entry X D h j i k := by
  by_cases hki : k = i
  · rw [hki]
  apply Subtype.ext
  rw [entry_val X D h j hki, entry_val X D h j (Ne.symm hki), mul_comm]

include hm

theorem row_orthogonal {j : Fin n} {u v : L} (hu : u ∈ rowSpace X D j)
    (hv : v ∈ LinearMap.ker D) : M ((column X j)⁻¹ * u * v) = 0 := by
  obtain ⟨a, ha, he⟩ := hu.1
  change column X j * a = u at he
  rw [← he, inv_mul_cancel_left₀ (column_ne_zero X D h j)]
  exact input_orthogonal X D M hm ha hv

theorem pair_cut (j : Fin n) {u : L} (hu : u ∈ LinearMap.ker D) (v : L) :
    M ((column X j)⁻¹ * u * cut (rowSpace X D j) v) = M ((column X j)⁻¹ * u * v) := by
  have hz := row_orthogonal X D h M hm (sub_cut_mem (rowSpace X D j) v) hu
  rw [mul_right_comm, mul_sub, map_sub, sub_eq_zero] at hz
  exact hz.symm

theorem pair_entry (j : Fin n) (u : plane X D j) {k i : Fin n} (hki : k ≠ i) :
    form X D M j u (entry X D h j k i) =
      M ((column X j)⁻¹ * u.val * (column X k * column X i)) := by
  rw [form_apply, entry_val X D h j hki, pair_cut X D h M hm j (plane_le_kernel X D j u.property)]

theorem pair_entries (j : Fin n) {k i m l : Fin n} (hki : k ≠ i) (hml : m ≠ l) :
    form X D M j (entry X D h j k i) (entry X D h j m l) =
      M ((column X j)⁻¹ * (column X k * column X i) * (column X m * column X l)) := by
  rw [pair_entry X D h M hm j _ hml, entry_val X D h j hki, mul_right_comm,
    pair_cut X D h M hm j (product_mem X D h hml), mul_right_comm]

theorem four (j : Fin n) {k i m l : Fin n} (hki : k ≠ i) (hkm : k ≠ m)
    (hil : i ≠ l) (hml : m ≠ l) :
    form X D M j (entry X D h j k i) (entry X D h j m l) =
      form X D M j (entry X D h j k m) (entry X D h j i l) := by
  rw [pair_entries X D h M hm j hki hml, pair_entries X D h M hm j hkm hil]
  congr 1
  ring

#print axioms form_apply
#print axioms form_symmetric
#print axioms product_mem
#print axioms entry_val
#print axioms entry_symmetric
#print axioms row_orthogonal
#print axioms pair_cut
#print axioms pair_entry
#print axioms pair_entries
#print axioms four

end BinaryHull.Plane
