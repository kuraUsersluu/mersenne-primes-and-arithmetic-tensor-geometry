import HullPairSpace

/-!
# The mixed products and the relative kernel

Let M be any space of dimension 2n + 1 containing U². Every element of
M killed by the output map is a sum of products of distinct columns.
Moreover each column times the kernel of the corresponding coordinate
on M lies in U times the relative kernel, giving 2n dimensions.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
  (X : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- Span of the ordered mixed column products. -/
def mixedSpace : Submodule (ZMod 2) L :=
  span (ZMod 2) {a : L | ∃ i j : Fin n, i ≠ j ∧ a = column X i * column X j}

theorem column_mul_mem_mixed {i : Fin n} {u : Fin n → ZMod 2} (hu : u i = 0) :
    column X i * X u ∈ mixedSpace X := by
  rw [column_expansion X u, Finset.mul_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases he : i = k
  · subst k
    simp [hu]
  rw [mul_smul_comm]
  exact smul_mem _ _ (subset_span ⟨i, k, he, rfl⟩)

include h

theorem mixed_le_kernel : mixedSpace X ≤ LinearMap.ker D := by
  apply span_le.mpr
  rintro _ ⟨i, j, hij, rfl⟩
  change D (column X i * X (Pi.single j 1)) = 0
  rw [column_output X D h, Pi.single_eq_of_ne hij, zero_smul]

variable (hn : 7 ≤ n) {M : Submodule (ZMod 2) L}
  (hm : LinearMap.range X * LinearMap.range X ≤ M)

include hm

theorem translated_coordinate_le (i : Fin n) :
    (M ⊓ LinearMap.ker ((LinearMap.proj i).comp D)).map
      (LinearMap.mulLeft (ZMod 2) (column X i)) ≤
      LinearMap.range X * (LinearMap.ker D ⊓ M) := by
  rintro _ ⟨a, ha, rfl⟩
  have hz : D a i = 0 := ha.2
  have hp (u v) : X u * X v ∈ M := hm (mul_mem_mul ⟨u, rfl⟩ ⟨v, rfl⟩)
  have hu : a - X (D a) * X 1 ∈ LinearMap.ker D ⊓ M := by
    refine ⟨?_, M.sub_mem ha.1 (hp _ _)⟩
    change D (a - X (D a) * X 1) = 0
    rw [map_sub, h, mul_one, sub_self]
  have hv : column X i * X (D a) ∈ LinearMap.ker D ⊓ M := by
    refine ⟨?_, hp (Pi.single i 1) _⟩
    change D (column X i * X (D a)) = 0
    rw [column_output X D h, hz, zero_smul]
  change column X i * a ∈ _
  rw [show column X i * a =
      column X i * (a - X (D a) * X 1) + X 1 * (column X i * X (D a)) by ring]
  exact add_mem (mul_mem_mul ⟨_, rfl⟩ hu) (mul_mem_mul ⟨1, rfl⟩ hv)

variable [FiniteDimensional (ZMod 2) L] (hd : finrank (ZMod 2) M = 2 * n + 1)

include hn hd

theorem mixed_eq_kernel_in : mixedSpace X = LinearMap.ker D ⊓ M := by
  apply le_antisymm
  · refine le_inf (mixed_le_kernel X D h) ?_
    apply span_le.mpr
    rintro _ ⟨i, j, _, rfl⟩
    exact hm (mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩)
  intro a ha
  obtain ⟨u, v, hu, hv, he⟩ :=
    kernel_expression_in X D h hn hm hd
      (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from
        fun he => Nat.zero_ne_one (congrArg Fin.val he)) ha
  rw [he]
  exact add_mem (column_mul_mem_mixed X hu) (column_mul_mem_mixed X hv)

theorem product_kernel_bound_in :
    2 * n ≤ finrank (ZMod 2) (LinearMap.range X * (LinearMap.ker D ⊓ M)) := by
  let i : Fin n := ⟨0, by omega⟩
  let f : L →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp D
  have hr := dimension_map_kernel f M
  have hl : finrank (ZMod 2) (M.map f) ≤ 1 := by
    simpa using Submodule.finrank_le (M.map f)
  have hs := finrank_mono (translated_coordinate_le X D h hm i)
  rw [translate_dim _ (column_ne_zero X D h i)] at hs
  change finrank (ZMod 2) ↥(M ⊓ LinearMap.ker f) ≤ _ at hs
  omega

#print axioms column_mul_mem_mixed
#print axioms mixed_le_kernel
#print axioms translated_coordinate_le
#print axioms mixed_eq_kernel_in
#print axioms product_kernel_bound_in

end BinaryHull
