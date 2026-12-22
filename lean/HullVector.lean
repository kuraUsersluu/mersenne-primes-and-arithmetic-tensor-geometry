import HullVectorRadical
import HullPencilsPair

/-!
# Excluding the smallest cubic space for binary common inputs

For n ≥ 7 and dim X² = 2n + 1, the space XU has dimension strictly
larger than 2n. Otherwise the product array in the binary plane carries
a nondegenerate vector-valued symmetric pairing satisfying the
four-index identity.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

variable [FiniteDimensional K L] (hn : 7 ≤ n)
  (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2 * n + 1)

include h hn hd

theorem small_cubic_impossible
    (hb : finrank K (LinearMap.range X * (LinearMap.ker D ⊓
      (LinearMap.range X * LinearMap.range X))) = 2 * n) : False := by
  let j : Fin n := ⟨0, by omega⟩
  have hc : 6 ≤ Fintype.card {i : Fin n // i ≠ j} := by
    change 6 ≤ Fintype.card {i : Fin n // ¬i = j}
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = j), Fintype.card_subtype_eq,
      Fintype.card_fin]
    omega
  refine vector_plane_impossible hc (Plane.product_plane_rank X D h hd j)
    (Plane.vectorForm X D j) (fun s t => Plane.productEntry X D h j s t)
    (Plane.vector_symmetric X D j) (Plane.vector_nondegenerate X D h hn hd hb j)
    (fun s t => Plane.product_entry_symmetric X D h j s t)
    (Plane.product_span X D h hn hd j) (Plane.product_difference X D h hn j) ?_
  intro k i m l hki hkm _ _ hil hml
  exact Plane.vector_four X D h j (fun he => hki (Subtype.ext he))
    (fun he => hkm (Subtype.ext he)) (fun he => hil (Subtype.ext he))
    (fun he => hml (Subtype.ext he))

theorem cubic_strict :
    2 * n < finrank K (LinearMap.range X * (LinearMap.ker D ⊓
      (LinearMap.range X * LinearMap.range X))) :=
  lt_of_le_of_ne (product_relative_kernel_bound X D h hn hd)
    (fun he => small_cubic_impossible X D h hn hd he.symm)

#print axioms small_cubic_impossible
#print axioms cubic_strict

end BinaryHull
