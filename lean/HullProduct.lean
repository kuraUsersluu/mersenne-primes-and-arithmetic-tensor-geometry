import HullCubicRows
import HullVector
import HullStars
import HullGrowth
import HullFunctional

/-!
# The dimension of the span of binary products

For a common input of size n ≥ 7 the square span has dimension at
least 2n+2, also when the ambient field has larger dimension.
-/

namespace BinaryHull

open Module Submodule Plane
local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v) (hn : 7 ≤ n)

include h hn

theorem product_impossible
    (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2*n+1) : False := by
  have hb := cubic_strict X D h hn hd
  choose β hβ using graph_exists X D h hn hd hb
  exact stars_impossible X (productKernel X D) β hn (input_injective X D h)
    (product_kernel_rank X D h hd) (fun _ _ => mixed_product_mem X D h)
    (two_rows X D h hn hd) hβ

theorem square_lower :
    2*n+2 ≤ finrank K (LinearMap.range X * LinearMap.range X) := by
  have := product_bound X D h hn
  by_contra! h'
  exact product_impossible X D h hn (by omega)

theorem combined_lower :
    max (2*n+2) (3*n-2-2*n/3) ≤ finrank K (LinearMap.range X * LinearMap.range X) := by
  have h₁ := square_lower X D h hn
  have h₂ := square_growth X D h (by omega)
  omega

#print axioms product_impossible
#print axioms square_lower
#print axioms combined_lower

end BinaryHull
