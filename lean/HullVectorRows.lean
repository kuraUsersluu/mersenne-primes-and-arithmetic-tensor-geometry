import HullPlane

/-!
# The projected rows inside the square span

Restrict the output kernel to the span of the products. The projection
along the j-th row is the same as for the ambient kernel. When the
square span has dimension 2n + 1, the projected rows span a plane.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- The output kernel within the span of products. -/
abbrev productKernel : Submodule K L :=
  LinearMap.ker D ⊓ (LinearMap.range X * LinearMap.range X)

/-- The projection of the relative kernel along row j. -/
noncomputable def productPlane (j : Fin n) : Submodule K L :=
  (productKernel X D).map (cut (rowSpace X D j))

theorem row_le_product (j : Fin n) : rowSpace X D j ≤ productKernel X D := by
  intro u hu
  refine ⟨hu.2, ?_⟩
  obtain ⟨a, ha, rfl⟩ := hu.1
  exact mul_mem_mul ⟨_, rfl⟩ ha

theorem product_plane_le (j : Fin n) : productPlane X D j ≤ productKernel X D := by
  rintro _ ⟨u, hu, rfl⟩
  have hs := row_le_product X D j (sub_cut_mem (rowSpace X D j) u)
  simpa only [sub_sub_cancel] using (productKernel X D).sub_mem hu hs

theorem product_plane_fixed {j : Fin n} {u : L} (hu : u ∈ productPlane X D j) :
    cut (rowSpace X D j) u = u := by
  obtain ⟨v, _, rfl⟩ := hu
  exact cut_fixed _ _

include h in
theorem mixed_product_mem {k i : Fin n} (hki : k ≠ i) :
    column X k * column X i ∈ productKernel X D :=
  ⟨product_mem X D h hki, mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩⟩

/-- The same mixed products, viewed in the smaller projected space. -/
noncomputable def productEntry (j k i : Fin n) : productPlane X D j :=
  ⟨(entry X D h j k i).val, by
    by_cases hki : k = i
    · simp [entry, hki]
    rw [entry_val X D h j hki]
    exact ⟨_, mixed_product_mem X D h hki, rfl⟩⟩

include h

theorem product_entry_val (j : Fin n) {k i : Fin n} (hki : k ≠ i) :
    (productEntry X D h j k i).val = cut (rowSpace X D j) (column X k * column X i) :=
  entry_val X D h j hki

theorem product_entry_symmetric (j k i : Fin n) :
    productEntry X D h j k i = productEntry X D h j i k :=
  Subtype.ext (congrArg (fun x : plane X D j => x.val) (entry_symmetric X D h j k i))

theorem row_mem (j : Fin n) {v : Fin n → K} (hv : v j = 0) :
    column X j * X v ∈ rowSpace X D j := by
  refine ⟨⟨X v, ⟨v, rfl⟩, rfl⟩, ?_⟩
  change D (column X j * X v) = 0
  rw [column_output X D h, hv, zero_smul]

variable [FiniteDimensional K L] (hn : 7 ≤ n)
  (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2 * n + 1)

include hn in
theorem product_difference (j : Fin n) (s t : {i : Fin n // i ≠ j}) (hst : s ≠ t) :
    ∃ i : {i : Fin n // i ≠ j}, i ≠ s ∧ i ≠ t ∧
      productEntry X D h j s i ≠ productEntry X D h j t i := by
  obtain ⟨i, his, hit, hi⟩ := row_difference X D h hn j s t hst
  exact ⟨i, his, hit, fun he => hi (Subtype.ext (congrArg (fun x : productPlane X D j => x.val) he))⟩

include hd in
theorem product_plane_rank (j : Fin n) : finrank K (productPlane X D j) = 2 := by
  have he : LinearMap.ker (cut (rowSpace X D j)) = rowSpace X D j := by
    ext u
    exact cut_eq_zero _ _
  have hr := dimension_map_kernel (cut (rowSpace X D j)) (productKernel X D)
  rw [he, inf_eq_right.mpr (row_le_product X D j)] at hr
  have hu : finrank K (productKernel X D) = n + 1 := product_kernel_rank X D h hd
  have hs := row_rank X D h j
  unfold productPlane
  omega

include hn hd in
theorem product_span (j : Fin n) (k : {i : Fin n // i ≠ j}) :
    span K {w | ∃ i : {i : Fin n // i ≠ j}, i ≠ k ∧ productEntry X D h j k i = w} = ⊤ := by
  let T := span K {w | ∃ i : {i : Fin n // i ≠ j}, i ≠ k ∧ productEntry X D h j k i = w}
  let S := T.map (productPlane X D j).subtype
  apply top_unique
  intro w _
  have hw : w.val ∈ S := by
    obtain ⟨a, ha, he⟩ := w.property
    obtain ⟨u, v, hu, hv, rfl⟩ := product_kernel_expression X D h hn hd k.property ha
    change cut (rowSpace X D j) _ = w.val at he
    rw [← he, map_add, (cut_eq_zero _ _).mpr (row_mem X D h j hv), add_zero,
      column_expansion X u, Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i = k.val
    · subst i
      simp [hu]
    rw [mul_smul_comm, map_smul]
    apply S.smul_mem
    by_cases hij : i = j
    · subst i
      rw [mul_comm, show column X k.val = X (Pi.single k.val 1) from rfl,
        (cut_eq_zero _ _).mpr (row_mem X D h j
        (show (Pi.single k.val 1 : Fin n → K) j = 0 from Pi.single_eq_of_ne k.property.symm _))]
      exact zero_mem _
    refine ⟨productEntry X D h j k i, subset_span ⟨⟨i, hij⟩, ?_, rfl⟩, ?_⟩
    · exact fun he' => hik (congrArg Subtype.val he')
    exact product_entry_val X D h j (Ne.symm hik)
  obtain ⟨w', hw', he'⟩ := hw
  have he : w' = w := Subtype.ext he'
  exact he ▸ hw'

#print axioms row_le_product
#print axioms product_plane_le
#print axioms product_plane_fixed
#print axioms mixed_product_mem
#print axioms product_entry_val
#print axioms product_entry_symmetric
#print axioms row_mem
#print axioms product_difference
#print axioms product_plane_rank
#print axioms product_span

end BinaryHull.Plane
