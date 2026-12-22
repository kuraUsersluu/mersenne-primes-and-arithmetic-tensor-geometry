import HullVectorForm

/-!
# Nondegeneracy on the projected product kernel

For a radical vector u write w = u/xⱼ. Each wxₖ is in X², and
every output coordinate except k vanishes on wxₖ. Subtracting the
element of X with k-th coefficient Dₖ(wxₖ) gives a multiplier sending
all of X into the relative kernel. Such a multiplier must vanish.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

variable [FiniteDimensional K L] (hn : 7 ≤ n)
  (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2 * n + 1)

variable (hb : finrank K (cubicSpace X D) = 2 * n)

include h hd hb

private theorem diagonal_product (j : Fin n) (u : productPlane X D j)
    (hu : ∀ v, vectorForm X D j u v = 0) (k : Fin n) :
    (column X j)⁻¹ * u.val * column X k ∈ LinearMap.range X * LinearMap.range X ∧
    ∀ i : Fin n, i ≠ k → D ((column X j)⁻¹ * u.val * column X k) i = 0 := by
  have hU := product_plane_le X D j u.property
  constructor
  · refine ((mul_mem_cubic X D h hd hb j _).mp ?_).1
    rw [← mul_assoc, mul_inv_cancel_left₀ (column_ne_zero X D h j), mul_comm]
    exact mul_mem_mul ⟨_, rfl⟩ hU
  intro i hik
  have he := hu (productEntry X D h j k i)
  rw [vector_apply, product_entry_val X D h j hik.symm, vector_cut X D h j hU,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  refine ((mul_mem_cubic X D h hd hb i _).mp ?_).2
  rw [mul_comm, mul_assoc ((column X j)⁻¹ * u.val)]
  exact he

include hn

theorem vector_nondegenerate (j : Fin n) (u : productPlane X D j)
    (hu : ∀ v, vectorForm X D j u v = 0) : u = 0 := by
  let w := (column X j)⁻¹ * u.val
  let a : Fin n → K := fun k => D (w * column X k) k
  have ht (k : Fin n) : (w - X a) * column X k ∈ productKernel X D := by
    obtain ⟨hk, hzero⟩ := diagonal_product X D h hd hb j u hu k
    rw [sub_mul]
    refine ⟨?_, Submodule.sub_mem _ hk (mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩)⟩
    change D (w * column X k - X a * column X k) = 0
    rw [map_sub, sub_eq_zero, mul_comm (X a), column_output X D h]
    funext i
    by_cases hik : i = k
    · subst i
      simp [a]
    rw [show D (w * column X k) i = 0 from hzero i hik]
    simp [Pi.single_eq_of_ne hik]
  have he : w = X a := sub_eq_zero.mp (multiplier_zero X D h hn hd ht)
  have hr : u.val ∈ rowSpace X D j := by
    refine ⟨⟨w, ⟨a, he.symm⟩, ?_⟩, (product_plane_le X D j u.property).1⟩
    change column X j * ((column X j)⁻¹ * u.val) = u.val
    exact mul_inv_cancel_left₀ (column_ne_zero X D h j) _
  have hz := (cut_eq_zero _ _).mpr hr
  rw [product_plane_fixed X D u.property] at hz
  exact Subtype.ext hz

#print axioms vector_nondegenerate

end BinaryHull.Plane
