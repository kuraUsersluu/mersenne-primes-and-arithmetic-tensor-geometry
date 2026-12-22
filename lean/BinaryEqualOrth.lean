import BinaryDimensions

/-!
# Edges from two nonadjacent vertices

Write V for the span of y. An edge joins i to k if yᵢ yₖ lies outside
V. Each edge product represents the unique nonzero class of V in the
annihilator of x. If i and j are nonadjacent, two edges from i and j
must end at the same vertex.
-/

namespace BinarySubrank.Lists

open Module

variable {J L : Type} [DecidableEq J] [Field L] [Algebra (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y : J → L} (h : Lists φ x y y)

include h

theorem pair_perp {i j : J} (hij : i ≠ j) : y i * y j ∈ perp φ x := by
  refine ⟨h.yz i j,fun k => ?_⟩
  rw [h.cycle.diag,if_neg (fun he => hij he.1)]

variable [Fintype J] [FiniteDimensional (ZMod 2) L]
  (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
include hd

/-- Two products outside the span of y differ by a vector in that span. -/
theorem pair_difference {i j k l : J} (hij : i ≠ j) (hkl : k ≠ l)
    (ha : y i * y j ∉ space (ZMod 2) y) (hb : y k * y l ∉ space (ZMod 2) y) :
    y i * y j - y k * y l ∈ space (ZMod 2) y := by
  exact (codim_one h.swap12.orthogonal (by rw [h.perp_dim hd,h.swap12.dim])
    (h.pair_perp hkl) hb (h.pair_perp hij)).resolve_left ha

private theorem test_column {t : L} (ht : t ∈ perp φ x) (hnt : t ∉ space (ZMod 2) y)
    {i : J} (ht0 : φ (t * y i) = 0) (v : L) (hv : v ∈ perp φ x) : φ (v * y i) = 0 := by
  rcases codim_one h.swap12.orthogonal (by rw [h.perp_dim hd,h.swap12.dim]) ht hnt hv with hv'|hv'
  · exact (h.cycle.orthogonal hv').2 i
  · have he := (h.cycle.orthogonal hv').2 i
    rwa [sub_mul,map_sub,ht0,sub_zero] at he

/-- Disjoint edges would force the product on the first edge into V.
The argument uses the annihilator of y only after establishing that
every vector perpendicular to x is also perpendicular to y. -/
theorem same_neighbor {i j k l : J} (hij : y i * y j ∈ space (ZMod 2) y)
    (hik : i ≠ k) (ha : y i * y k ∉ space (ZMod 2) y)
    (hjl : j ≠ l) (hb : y j * y l ∉ space (ZMod 2) y) : k = l := by
  by_contra hkl
  have ha' := h.pair_perp hik
  have hb' := h.pair_perp hjl
  have hj (v : L) (hv : v ∈ perp φ x) : φ (v * y j) = 0 := by
    refine h.test_column hd ha' ha ?_ v hv
    rw [mul_right_comm]
    exact (h.cycle.orthogonal hij).2 k
  have hi (v : L) (hv : v ∈ perp φ x) : φ (v * y i) = 0 := by
    refine h.test_column hd hb' hb ?_ v hv
    rw [mul_right_comm, mul_comm (y j)]
    exact (h.cycle.orthogonal hij).2 l
  have hle : perp φ x ≤ perp φ y := by
    intro v hv
    refine ⟨hv.1,fun p => ?_⟩
    by_cases hp : p = k
    · subst p
      refine h.test_column hd hb' hb ?_ v hv
      rw [mul_comm (y j), mul_right_comm]
      exact hj _ (h.pair_perp (Ne.symm hkl))
    · refine h.test_column hd ha' ha ?_ v hv
      rw [mul_comm (y i), mul_right_comm]
      exact hi _ (h.pair_perp (Ne.symm hp))
  have hab : φ (y i * y k * (y j * y l)) = 0 := by
    rw [show y i * y k * (y j * y l) = y k * y l * (y i * y j) by ac_rfl]
    exact perp_zero (hle (h.pair_perp hkl)) hij
  apply ha
  apply h.swap12.annihilator hd _ (hle ha')
  intro v hv
  rcases codim_one h.cycle.orthogonal (by rw [h.swap12.perp_dim hd,h.swap12.dim])
      (hle hb') hb hv with hv' | hv'
  · exact perp_zero (hle ha') hv'
  · have he := perp_zero (hle ha') hv'
    rwa [mul_sub,map_sub,hab,sub_zero] at he

#print axioms pair_perp
#print axioms pair_difference
#print axioms same_neighbor

end BinarySubrank.Lists
