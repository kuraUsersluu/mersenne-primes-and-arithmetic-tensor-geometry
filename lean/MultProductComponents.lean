import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

/-!
# Multiplication and linear functionals on a product of fields

We keep the original vectors when passing to a smaller collection S.
Their projections are vectors in the product indexed by S.
-/

namespace TraceSubrank

open Finset Module
variable (K : Type) [Field K] {ι : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

noncomputable def capacity (S : Finset ι) : ℕ :=
  ∑ i ∈ S, (finrank K (L i) + 1) / 2

noncomputable def project (S : Finset ι) : (∀ i, L i) →ₗ[K] (∀ i : S, L i) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem project_apply (S : Finset ι) (x : ∀ i, L i) (i : S) :
    project K L S x i = x i := rfl

variable [∀ i, FiniteDimensional K (L i)]

/-- Each odd degree contributes one unit to the rounding error. -/
theorem dimension_identity (S : Finset ι) :
    finrank K (∀ i : S, L i) + (S.filter fun i => Odd (finrank K (L i))).card =
      2 * capacity K L S := by
  rw [Module.finrank_pi_fintype, sum_coe_sort S (fun i => finrank K (L i)),
    capacity, mul_sum]
  have eq : (S.filter fun i => Odd (finrank K (L i))).card =
      ∑ i ∈ S, if Odd (finrank K (L i)) then (1 : ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
  rw [eq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.odd_iff]
  split <;> omega

theorem dimension_bound (S : Finset ι) :
    finrank K (∀ i : S, L i) ≤ 2 * capacity K L S := by
  rw [← dimension_identity]
  exact Nat.le_add_right _ _

#print axioms dimension_identity
#print axioms dimension_bound

end TraceSubrank

namespace MultProduct

open Finset Module TraceSubrank
variable (K : Type) [Field K] {ι : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (φ : ∀ i, L i →ₗ[K] K)

/-- The form on the components indexed by S. -/
noncomputable def form (S : Finset ι) (x y z : ∀ i, L i) : K :=
  ∑ i ∈ S, φ i (x i * y i * z i)

def Diagonal (A : Finset ι) {J : Type} [DecidableEq J] (x y z : J → ∀ i, L i) : Prop :=
  ∀ i j k, form K L φ A (x i) (y j) (z k) = if i = j ∧ j = k then 1 else 0

/-- A contraction in the first and third slots. -/
noncomputable def middle (S : Finset ι) (x z : ∀ i, L i) : (∀ i, L i) →ₗ[K] K where
  toFun y := form K L φ S x y z
  map_add' y y' := by
    simp only [form, Pi.add_apply, mul_add, add_mul, map_add, sum_add_distrib]
  map_smul' r y := by
    simp only [form, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, map_smul,
      RingHom.id_apply, smul_sum]

/-- The bilinear form on the actual product of the fields in S. -/
noncomputable def pairing (S : Finset ι) (x : ∀ i, L i) :
    (∀ i : S, L i) →ₗ[K] (∀ i : S, L i) →ₗ[K] K where
  toFun y :=
    { toFun := fun z => ∑ i : S, φ i (x i * y i * z i)
      map_add' := by
        intro z z'
        simp only [Pi.add_apply, mul_add, map_add, sum_add_distrib]
      map_smul' := by
        intro r z
        simp only [Pi.smul_apply, mul_smul_comm, map_smul, RingHom.id_apply, smul_sum] }
  map_add' y y' := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      mul_add, add_mul, map_add, sum_add_distrib]
  map_smul' r y := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply, smul_sum]

theorem pairing_project (S : Finset ι) (x y z : ∀ i, L i) :
    pairing K L φ S x (project K L S y) (project K L S z) = form K L φ S x y z := by
  exact sum_coe_sort S (fun i => φ i (x i * y i * z i))

/-- Only the components where the contracting vector is nonzero contribute. -/
theorem support_sum [∀ i, DecidableEq (L i)] (A : Finset ι) (x y z : ∀ i, L i) :
    form K L φ (A.filter fun i => x i ≠ 0) x y z = form K L φ A x y z := by
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  simp only [mem_filter, hi, true_and, ne_eq, not_not] at hn
  simp [hn]

theorem remove [DecidableEq ι] {A S : Finset ι} (h : S ⊆ A) (x y z : ∀ i, L i)
    (hy : project K L S y = 0) :
    form K L φ (A \ S) x y z = form K L φ A x y z := by
  have hz : form K L φ S x y z = 0 := by
    rw [← pairing_project, hy, map_zero, LinearMap.zero_apply]
  have ht : form K L φ (A \ S) x y z + form K L φ S x y z =
      form K L φ A x y z := sum_sdiff h
  rwa [hz,add_zero] at ht

/-- A nonzero functional on each active component suffices. No assumption
on characteristic, finiteness or separability is needed here. -/
theorem nondegenerate (S : Finset ι) (hφ : ∀ i ∈ S, φ i ≠ 0) (x : ∀ i, L i)
    (hx : ∀ i ∈ S, x i ≠ 0) (y : ∀ i : S, L i)
    (h : ∀ z, pairing K L φ S x y z = 0) : y = 0 := by
  classical
  funext i
  change y i = 0
  by_contra hy
  apply hφ i i.property
  ext c
  let z := Function.update (0 : ∀ j : S, L j) i (c / (x i * y i))
  have he := h z
  change (∑ j : S, φ j (x j * y j * z j)) = 0 at he
  rw [sum_eq_single i] at he
  · have hn : x i * y i ≠ 0 := mul_ne_zero (hx _ i.property) hy
    simpa only [z, Function.update_self, mul_div_cancel₀ _ hn, LinearMap.zero_apply] using he
  · intro j _ hj
    simp [z, Function.update_of_ne hj]
  · simp

#print axioms pairing_project
#print axioms support_sum
#print axioms remove
#print axioms nondegenerate

end MultProduct
