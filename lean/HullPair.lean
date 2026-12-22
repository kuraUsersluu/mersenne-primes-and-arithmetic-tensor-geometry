import HullPairMixed

/-!
# The kernel of dimension n + 1 controlled by each pair of columns

The first group of results assumes that the product space U² has
dimension 2n + 1. The second takes the whole extension to have dimension
2n + 1. In both groups the preceding theorems apply to a subspace M
containing U², using M = U² and M = L, respectively.
-/

namespace BinaryHull

open Module Submodule

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
  (X : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
  (h : ∀ u v, D (X u * X v) = u * v)

variable (hn : 7 ≤ n)

include h

section Product

variable (hd : finrank (ZMod 2) (LinearMap.range X * LinearMap.range X) = 2 * n + 1)
include hd

theorem product_kernel_rank :
    finrank (ZMod 2) ↥(LinearMap.ker D ⊓ (LinearMap.range X * LinearMap.range X)) = n + 1 :=
  kernel_rank_in X D h le_rfl hd

include hn

theorem product_pair_rank {i j : Fin n} (hij : i ≠ j) :
    finrank (ZMod 2) (pairSpace X i j) = n + 3 :=
  (pair_exact_in X D h hn le_rfl hd hij).1

theorem product_kernel_le_pair {i j : Fin n} (hij : i ≠ j) :
    LinearMap.ker D ⊓ (LinearMap.range X * LinearMap.range X) ≤ pairSpace X i j :=
  (pair_exact_in X D h hn le_rfl hd hij).2

theorem product_kernel_expression {i j : Fin n} (hij : i ≠ j) {a : L}
    (ha : a ∈ LinearMap.ker D ⊓ (LinearMap.range X * LinearMap.range X)) :
    ∃ u v, u i = 0 ∧ v j = 0 ∧ a = column X i * X u + column X j * X v :=
  kernel_expression_in X D h hn le_rfl hd hij ha

theorem mixed_eq_product_kernel :
    mixedSpace X = LinearMap.ker D ⊓ (LinearMap.range X * LinearMap.range X) :=
  mixed_eq_kernel_in X D h hn le_rfl hd

theorem product_relative_kernel_bound :
    2 * n ≤ finrank (ZMod 2) (LinearMap.range X *
      (LinearMap.ker D ⊓ (LinearMap.range X * LinearMap.range X))) :=
  product_kernel_bound_in X D h hn le_rfl hd

end Product

section Ambient

variable (hd : finrank (ZMod 2) L = 2 * n + 1)
include hd

omit h [FiniteDimensional (ZMod 2) L] in
private theorem ambient_rank : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) L) = 2 * n + 1 := by
  rw [finrank_top, hd]

omit hd in
theorem kernel_rank (_hn : 7 ≤ n) (hdim : finrank (ZMod 2) L = 2 * n + 1) :
    finrank (ZMod 2) (LinearMap.ker D) = n + 1 := by
  have hr := kernel_rank_in X D h le_top (ambient_rank hdim)
  rw [inf_top_eq] at hr
  exact hr

include hn

theorem pair_rank {i j : Fin n} (hij : i ≠ j) :
    finrank (ZMod 2) (pairSpace X i j) = n + 3 :=
  (pair_exact_in X D h hn le_top (ambient_rank hd) hij).1

theorem kernel_le_pair {i j : Fin n} (hij : i ≠ j) :
    LinearMap.ker D ≤ pairSpace X i j := by
  simpa only [inf_top_eq] using (pair_exact_in X D h hn le_top (ambient_rank hd) hij).2

theorem kernel_expression {i j : Fin n} (hij : i ≠ j) {a : L}
    (ha : a ∈ LinearMap.ker D) :
    ∃ u v, u i = 0 ∧ v j = 0 ∧ a = column X i * X u + column X j * X v :=
  kernel_expression_in X D h hn le_top (ambient_rank hd) hij ⟨ha, by trivial⟩

theorem mixed_eq_kernel : mixedSpace X = LinearMap.ker D := by
  simpa only [inf_top_eq] using mixed_eq_kernel_in X D h hn le_top (ambient_rank hd)

theorem product_kernel_bound :
    2 * n ≤ finrank (ZMod 2) (LinearMap.range X * LinearMap.ker D) := by
  have hr := product_kernel_bound_in X D h hn le_top (ambient_rank hd)
  rw [inf_top_eq] at hr
  exact hr

end Ambient

#print axioms product_kernel_rank
#print axioms product_pair_rank
#print axioms product_kernel_le_pair
#print axioms product_kernel_expression
#print axioms mixed_eq_product_kernel
#print axioms product_relative_kernel_bound
#print axioms kernel_rank
#print axioms pair_rank
#print axioms kernel_le_pair
#print axioms kernel_expression
#print axioms mixed_eq_kernel
#print axioms product_kernel_bound

end BinaryHull
