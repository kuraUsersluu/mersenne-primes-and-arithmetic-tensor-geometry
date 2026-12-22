import BinaryDimensions

/-!
# Intersections of three spans

The annihilators of two distinct lists meet exactly in the span of
the third. Over the binary field a column outside the intersection
pairs to one with every other column outside it in the same list.
-/

namespace BinarySubrank.Lists

open Module

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L]
  [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y z : J → L} (h : Lists φ x y z)
  (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)

include h hd

theorem in_first (hsep : space (ZMod 2) y ≠ space (ZMod 2) z)
    {u : L} (hy : u ∈ perp φ y) (hz : u ∈ perp φ z) : u ∈ space (ZMod 2) x := by
  by_contra hu
  have hp : perp φ y ≤ perp φ z := by
    intro v hv
    rcases codim_one h.orthogonal (by rw [h.swap12.perp_dim hd,h.dim]) hy hu hv with h₁|h₁
    · exact h.swap23.orthogonal h₁
    · exact sub_add_cancel v u ▸ (perp φ z).add_mem (h.swap23.orthogonal h₁) hz
  have hs : space (ZMod 2) z ≤ space (ZMod 2) y := by
    intro w hw
    apply h.swap12.annihilator hd w (h.cycle.swap12.orthogonal hw)
    intro v hv
    rw [mul_comm]
    exact perp_zero (hp hv) hw
  exact hsep (Submodule.eq_of_le_of_finrank_eq hs (by rw [h.cycle.cycle.dim,h.cycle.dim])).symm

theorem in_third (hxy : space (ZMod 2) x ≠ space (ZMod 2) y)
    {u : L} (hx : u ∈ space (ZMod 2) x) (hy : u ∈ space (ZMod 2) y) :
    u ∈ space (ZMod 2) z :=
  h.cycle.cycle.in_first hd hxy (h.swap12.orthogonal hy) (h.orthogonal hx)

theorem outside_square (hxz : space (ZMod 2) x ≠ space (ZMod 2) z)
    {u : L} (hx : u ∈ space (ZMod 2) x) (hy : u ∉ space (ZMod 2) y) :
    φ (u * u) = 1 := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (φ (u*u)) with he|he
  · have hu := h.swap23.orthogonal hx
    have hz : u ∈ space (ZMod 2) z := by
      apply h.cycle.cycle.annihilator hd u hu
      intro v hv
      rcases codim_one h.cycle.orthogonal (by rw [h.cycle.cycle.perp_dim hd,h.cycle.dim])
          hu hy hv with hv'|hv'
      · exact perp_zero (h.orthogonal hx) hv'
      · have hz := perp_zero (h.orthogonal hx) hv'
        rwa [mul_sub,map_sub,he,sub_zero] at hz
    exact (hy (h.swap23.in_third hd hxz hx hz)).elim
  · exact he

theorem outside_sub {u v : L} (hu : u ∈ space (ZMod 2) x) (hu' : u ∉ space (ZMod 2) y)
    (hv : v ∈ space (ZMod 2) x) (hv' : v ∉ space (ZMod 2) y) :
    u - v ∈ space (ZMod 2) y :=
  (codim_one h.cycle.orthogonal (by rw [h.cycle.cycle.perp_dim hd,h.cycle.dim])
    (h.swap23.orthogonal hv) hv' (h.swap23.orthogonal hu)).resolve_left hu'

theorem outside_pair (hxz : space (ZMod 2) x ≠ space (ZMod 2) z)
    (ha : ∀ i, x i ∉ space (ZMod 2) y) (i j : J) : φ (x i * x j) = 1 := by
  have ht := h.outside_sub hd (in_space _ x j) (ha j) (in_space _ x i) (ha i)
  have he := perp_zero (h.first i) ht
  rwa [mul_sub,map_sub,sub_eq_zero,h.outside_square hd hxz (in_space _ x i) (ha i)] at he

#print axioms in_first
#print axioms in_third
#print axioms outside_square
#print axioms outside_sub
#print axioms outside_pair

end BinarySubrank.Lists
