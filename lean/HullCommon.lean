import HullRanks
import HullPlaneRows
import HullPlaneProjection

/-!
# A common functional at the degree bound

Suppose the binary extension has degree 2n+1 and n ≥ 7. For each i the
functional Dᵢ(· / xᵢ) has a pairing of rank at most one with the mixed
products. The agreement theorem makes these n functionals equal.
-/

namespace BinaryHull

open Module Submodule ProductSpaces Plane

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

def columnForm (i : Fin n) : L →ₗ[K] K :=
  ((LinearMap.proj i).comp D).comp (LinearMap.mulLeft K (column X i)⁻¹)

include h

theorem columnForm_mul (i : Fin n) (w : L) :
    columnForm X D i (column X i * w) = D w i := by
  change D ((column X i)⁻¹ * (column X i * w)) i = _
  rw [inv_mul_cancel_left₀ (column_ne_zero X D h i)]

theorem columnForm_ne (i : Fin n) : columnForm X D i ≠ 0 := by
  intro he
  have hz := columnForm_mul X D h i (column X i * X 1)
  rw [he, column_output X D h] at hz
  simp at hz

theorem row_right (i : Fin n) :
    rowSpace X D i ≤ rightKernel X D (columnForm X D i) := by
  rintro _ ⟨⟨_,⟨v,rfl⟩,rfl⟩,hv⟩
  change D (column X i * X v) = 0 at hv
  have hi : v i = 0 := by
    rw [column_output X D h] at hv
    simpa using congrFun hv i
  rw [mem_rightKernel]
  refine ⟨hv,?_⟩
  intro u
  change columnForm X D i (X u * (column X i * X v)) = 0
  rw [mul_left_comm, columnForm_mul X D h, h, Pi.mul_apply, hi, mul_zero]

variable [FiniteDimensional K L] (hn : 7 ≤ n) (hd : finrank K L = 2*n+1)

include hn hd

theorem columnForm_rank (i : Fin n) :
    n ≤ finrank K (eligible X D (columnForm X D i)) + 1 := by
  apply small_rank X D h hn _ (kernel_rank X D h hn hd)
    (rowSpace X D i) (row_right X D h i) (row_rank X D h i)
  intro j k hjk
  obtain ⟨l,hl,hl',hne⟩ := distinguish X D h hn i hjk
  exact ⟨l,hl,hl',fun hu => hne hu.1⟩

theorem columnForms_equal (i j : Fin n) : columnForm X D i = columnForm X D j :=
  functionals_equal X D h hn _ _ (columnForm_ne X D h i) (columnForm_ne X D h j)
    (columnForm_rank X D h hn hd i) (columnForm_rank X D h hn hd j)

theorem common_form : ∃ M : L →ₗ[K] K, ∀ i w, M (column X i * w) = D w i := by
  let j : Fin n := ⟨0,by omega⟩
  refine ⟨columnForm X D j,?_⟩
  intro i w
  rw [columnForms_equal X D h hn hd j i, columnForm_mul X D h]

#print axioms columnForm_mul
#print axioms columnForm_ne
#print axioms row_right
#print axioms columnForm_rank
#print axioms columnForms_equal
#print axioms common_form

end BinaryHull
