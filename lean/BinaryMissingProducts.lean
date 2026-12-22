import BinaryDimensions

/-!
# Products when one coordinate vanishes on the common intersection

Suppose that all first columns except xₛ belong to both other spans and
that φ(xₛ²) = 1. The product xᵢ xⱼ for distinct i,j ≠ s has at most the
three coordinates i,j,s in the first list. Its coordinate at s is the
product of the coordinates of xᵢ and xⱼ at s in the other two lists.
-/

namespace BinarySubrank.Lists

open Module Finset

variable {J L : Type} [DecidableEq J] [Field L] [Algebra (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y z : J → L} (h : Lists φ x y z)

include h

/-- To test against yₖ choose the index different from k as the first input,
and write the other column in the third span. -/
theorem missing_perp {i j : J} (hij : i ≠ j)
    (hy : x j ∈ space (ZMod 2) y)
    (hi : x i ∈ space (ZMod 2) z) (hj : x j ∈ space (ZMod 2) z) :
    x i * x j ∈ perp φ y := by
  refine ⟨perp_zero (h.first i) hy, ?_⟩
  intro k
  by_cases hjk : j = k
  · subst k
    rw [mul_comm (x i)]
    exact h.swap23.swap12.entry hj hij
  · exact h.swap23.swap12.entry hi hjk

variable [Fintype J]

private theorem missing_coefficient {s : J} (hs : φ (x s * x s) = 1)
    (hy : ∀ i, i ≠ s → x i ∈ space (ZMod 2) y)
    {u : L} (hu : u ∈ space (ZMod 2) x) :
    φ (u * x s) = φ (u * y s * z s) := by
  conv_lhs => rw [h.expand hu]
  rw [sum_mul, map_sum, sum_eq_single_of_mem s (mem_univ s)]
  · rw [smul_mul_assoc, map_smul, hs, smul_eq_mul, mul_one]
  · intro i _ his
    rw [smul_mul_assoc, map_smul, mul_comm (x i), perp_zero (h.first s) (hy i his),
      smul_zero]

variable [FiniteDimensional (ZMod 2) L]
  (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)

include hd

/-- Pairing with xₛ distinguishes the two cosets of the second span in
the annihilator of the third list. -/
private theorem missing_cross {s i k : J} (hs : φ (x s * x s) = 1)
    (hi : x i ∈ space (ZMod 2) z) (hik : i ≠ k) (hsk : s ≠ k) :
    x i * y k ∈ space (ZMod 2) y := by
  have hs' : x s ∉ space (ZMod 2) y := by
    intro hy
    exact one_ne_zero (hs.symm.trans (perp_zero (h.first s) hy))
  have hm : x i * y k ∈ perp φ z := by
    refine ⟨h.xy i k, fun j => ?_⟩
    rw [h.diag, if_neg (fun he => hik he.1)]
  rcases codim_one h.cycle.orthogonal (by rw [h.swap23.swap12.perp_dim hd,h.swap12.dim])
      (h.swap23.first s) hs' hm with hv | hv
  · exact hv
  · have he := perp_zero (h.first s) hv
    have hz : φ (x s * (x i * y k)) = 0 := by
      rw [← mul_assoc, mul_comm (x s)]
      exact h.swap23.swap12.entry hi hsk
    rw [mul_sub, map_sub, hz, hs, sub_eq_zero] at he
    exact (zero_ne_one he).elim

/-- The only possible coefficient outside i,j is the factored coefficient at s. -/
theorem missing_product (s : J) (hs : φ (x s * x s) = 1)
    (hy : ∀ i, i ≠ s → x i ∈ space (ZMod 2) y)
    (hz : ∀ i, i ≠ s → x i ∈ space (ZMod 2) z)
    {i j : J} (his : i ≠ s) (hjs : j ≠ s) (hij : i ≠ j)
    (hm : x i * x j ∈ space (ZMod 2) x) :
    ∃ a b : ZMod 2, x i * x j = a • x i + b • x j +
      (φ (x i * z s * x s) * φ (y s * x j * x s)) • x s := by
  let c (k : J) := φ (x i * x j * y k * z k)
  have he : c s = φ (x i * z s * x s) * φ (y s * x j * x s) :=
    (h.missing_coefficient hs hy hm).symm.trans (h.cycle.shared (hy i his) (hz j hjs) s)
  have hzero (k : J) (hki : k ≠ i) (hkj : k ≠ j) (hks : k ≠ s) : c k = 0 := by
    have hi := h.missing_cross hd hs (hz i his) hki.symm hks.symm
    have hj := h.swap23.missing_cross hd hs (hy j hjs) hkj.symm hks.symm
    unfold c
    rw [show x i * x j * y k * z k = (x i * y k) * (x j * z k) by ac_rfl]
    exact perp_zero (h.cycle.orthogonal hi) hj
  refine ⟨c i, c j, ?_⟩
  calc
    x i * x j = ∑ k, c k • x k := h.expand hm
    _ = ∑ k ∈ ({i,j,s} : Finset J), c k • x k := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [hzero k hk.1 hk.2.1 hk.2.2, zero_smul]
    _ = _ := by
      rw [sum_insert (by simp [hij,his]), sum_insert (by simpa using hjs),
        sum_singleton, he, add_assoc]

#print axioms missing_perp
#print axioms missing_product

end BinarySubrank.Lists
