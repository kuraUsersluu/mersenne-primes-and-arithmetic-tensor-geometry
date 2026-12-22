import HullSpecialize
import HullProduct

/-!
# Square-span bounds over arbitrary extensions of the binary field

Both the diagonal equations and the dimension on the right hand side
survive specialization. The bounds therefore do not depend on the
dimension or algebraicity of the ambient field.
-/

namespace BinaryHull

open Module
local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v) (hn : 7 ≤ n)

include h

theorem square_growth_any (hn : 2 ≤ n) :
    7 * n ≤ 3 * finrank K (LinearMap.range X * LinearMap.range X) + 6 := by
  obtain ⟨F, hF, hKF, hdim, X', D', h', hr⟩ := specialize_square X D h
  rw [← hr]
  exact square_growth X' D' h' hn

include hn

theorem combined_lower_any :
    max (2*n+2) (3*n-2-2*n/3) ≤ finrank K (LinearMap.range X * LinearMap.range X) := by
  obtain ⟨F, hF, hKF, hdim, X', D', h', hr⟩ := specialize_square X D h
  rw [← hr]
  exact combined_lower X' D' h' hn

theorem square_lower_any :
    2*n+2 ≤ finrank K (LinearMap.range X * LinearMap.range X) :=
  (le_max_left _ _).trans (combined_lower_any X D h hn)

#print axioms square_growth_any
#print axioms combined_lower_any
#print axioms square_lower_any

end BinaryHull
