import AnchorSupportBoundBasic
import AnchorAction

/-!
# A lower bound for the support of a common element

The two excess dimensions in the right-hand side measure how far
the pairwise intersections are above the orthogonality bound.
-/

namespace BinaryAnchor.LocalData

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}
variable {e : L} {s : Finset (Fin m)}
variable [FiniteDimensional K L] (h : LocalData X Y Z f)
include h

theorem support_bound {c : ℕ} (hd : finrank K L = 2*m+1+c)
    (he : e ≠ 0) (hx : e ∈ LinearMap.range X)
    (hy : e ∈ LinearMap.range Y) (hz : e ∈ LinearMap.range Z)
    (hsx : ∀ i ∉ s, coeff X e i = 0)
    (hsy : ∀ i ∉ s, coeff Y e i = 0)
    (hsz : ∀ i ∉ s, coeff Z e i = 0) :
    m + 1 ≤ 3 * s.card + 2 * (c - (m - finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z)))
      + (c - (m - finrank K ↥(LinearMap.range X ⊓ LinearMap.range Y))) := by
  obtain ⟨A, ha, hA⟩ := h.action_rank hd hy hz hsy hsz
  obtain ⟨B, hb, hB⟩ := h.cycle.cycle.action_rank hd hx hy hsx hsy
  have hdim := h.support_bound_of_spaces he hx hsx hA hB
  omega

#print axioms support_bound

end BinaryAnchor.LocalData
