import BinaryCrossTerms
import BinaryRemainder

/-!
# Binary cross products with a constant difference

For fixed j there are at most three nonzero pairs of binary coefficients
(B,D). Each pair determines at most one xᵢ when xᵢ − yᵢ is fixed.
-/

namespace BinarySubrank.Lists

open Finset Module

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L] [Algebra (ZMod 2) L]
  {x y z : J → L} {φ : L →ₗ[ZMod 2] ZMod 2} (h : Lists φ x y z)

include h

private theorem shifted_y (j : J) (a : ZMod 2) :
    y j - algebraMap (ZMod 2) L a ≠ 0 := by
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) a with rfl | rfl
  · rw [map_zero,sub_zero]
    exact entry_ne_zero h.swap12.independent j
  · rw [map_one]
    exact sub_ne_zero.mpr (entry_ne_one h.swap12.independent j)

/-- With a common difference, the cross product formula in one fixed
column gives an injection of all other indices into the three nonzero
pairs of binary scalars. -/
theorem cross_bound (j : J) (A : ZMod 2)
    (hp : ∀ i, i ≠ j → ∃ B D : ZMod 2, x i * y j = A • x i + B • y i + D • y j)
    (d : L) (he : ∀ i, x i - y i = d) : Fintype.card J ≤ 4 := by
  let S := univ.erase j
  let P := (univ : Finset (ZMod 2 × ZMod 2)).erase (0,0)
  have hs (i : S) : ∃ p : P, x i * (y j - algebraMap (ZMod 2) L (A + p.val.1)) =
      p.val.2 • y j - p.val.1 • d := by
    obtain ⟨B,D,hBD⟩ := hp i (mem_erase.mp i.property).1
    have heq : x i * (y j - algebraMap (ZMod 2) L (A+B)) = D • y j - B • d := by
      rw [mul_sub, mul_comm (x i) (algebraMap _ _ _), ← Algebra.smul_def, add_smul,
        hBD, ← he i, smul_sub, add_assoc, add_sub_add_left_eq_sub, sub_sub_eq_add_sub,
        add_comm (B • y i)]
    have hn : (B,D) ≠ ((0,0) : ZMod 2 × ZMod 2) := by
      intro hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      rw [zero_smul,zero_smul,sub_zero] at heq
      exact mul_ne_zero (entry_ne_zero h.independent i) (h.shifted_y j _) heq
    exact ⟨⟨(B,D),mem_erase.mpr ⟨hn,mem_univ _⟩⟩,heq⟩
  choose p hp' using hs
  have hin : Function.Injective p := by
    intro i k hik
    have hi := hp' i
    rw [hik, ← hp' k] at hi
    exact Subtype.ext (entry_injective h.independent
      (mul_right_cancel₀ (h.shifted_y j _) hi))
  have hc : S.card ≤ P.card := card_le_card_of_injective hin
  unfold S P at hc
  rw [card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _),
    card_univ, card_univ, Fintype.card_prod, ZMod.card] at hc
  omega

/-- In dimension 2m + 2 the normalized diagonal with m + 1 entries
cannot have both constant first-list pairings equal to one and a fixed
difference between the first two lists when m ≥ 5. -/
theorem cross_impossible [FiniteDimensional (ZMod 2) L] (hn : 5 ≤ Fintype.card J)
    (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
    (hxx : ∀ i j, φ (x i * x j) = 1) (d : L) (he : ∀ i, x i - y i = d) : False := by
  obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,hA⟩ := h.cross_form hd hxx j
  have hb := h.cross_bound j A hA d he
  omega

#print axioms cross_bound
#print axioms cross_impossible

end BinarySubrank.Lists
