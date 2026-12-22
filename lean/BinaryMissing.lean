import BinaryMissingProducts
import BinaryRemainder
import BinaryPlanes

/-!
# A coordinate vanishing on the common intersection

Remove the exceptional first column. The coefficient of this column
in each remaining mixed product factors as f(i)g(j). A zero value
of either function forces a row of two-term products. Otherwise
both functions are identically one, giving a common remainder.
-/

namespace BinarySubrank

open Finset Module

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L]
  [CharP L 2] [Algebra (ZMod 2) L]

/-- A binary remainder with separated coefficients already gives the
four-column obstruction, including the case where some coefficients vanish. -/
theorem no_factored_remainder {u : J → L} (hn : 4 ≤ Fintype.card J)
    (hi : LinearIndependent (ZMod 2) (fun i : Option J => i.elim (1 : L) u))
    (f g : J → ZMod 2) (T : L)
    (hp : ∀ i j, i ≠ j → ∃ a b : ZMod 2,
      u i * u j = a • u i + b • u j + (f i * g j) • T) : False := by
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hf (i : J) : f i = 1 := by
    rcases bit (f i) with h0 | h1
    · exfalso
      apply no_line (by omega) hi i
      intro j hij
      obtain ⟨a,b,he⟩ := hp i j hij
      exact ⟨a,b,by simpa only [h0,zero_mul,zero_smul,add_zero] using he⟩
    · exact h1
  have hg (j : J) : g j = 1 := by
    rcases bit (g j) with h0 | h1
    · exfalso
      apply no_line (by omega) hi j
      intro i hji
      obtain ⟨a,b,he⟩ := hp i j hji.symm
      refine ⟨b,a,?_⟩
      rw [mul_comm, he, h0, mul_zero, zero_smul, add_zero, add_comm]
    · exact h1
  apply no_remainder hn hi T
  intro i j hij
  obtain ⟨a,b,he⟩ := hp i j hij
  exact ⟨a,b,by simpa only [hf,hg,one_mul,one_smul] using he⟩

namespace Lists

variable [FiniteDimensional (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y z : J → L}

/-- When the first list has a missing coordinate at s, its other entries
belong to the second and third spans. At least four such entries yield
a contradiction if those two spans are distinct. -/
theorem missing_impossible (h : Lists φ x y z) (hn : 5 ≤ Fintype.card J)
    (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
    (s : J) (hs : φ (x s * x s) = 1)
    (hy : ∀ i, i ≠ s → x i ∈ space (ZMod 2) y)
    (hz : ∀ i, i ≠ s → x i ∈ space (ZMod 2) z)
    (hsep : space (ZMod 2) y ≠ space (ZMod 2) z) : False := by
  let S := univ.erase s
  have hc : 4 ≤ Fintype.card S := by
    rw [Fintype.card_coe, show S = univ.erase s from rfl, card_erase_of_mem (mem_univ s),
      card_univ]
    omega
  let e : Option S → Option J := Option.map Subtype.val
  have hinj : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e]
  have hi : LinearIndependent (ZMod 2) (fun i : Option S =>
      i.elim (1 : L) (fun j : S => x j)) := by
    have he : (fun i : Option S => i.elim (1 : L) (fun j : S => x j)) =
        (fun i : Option J => i.elim (1 : L) x) ∘ e := by
      funext i
      cases i <;> rfl
    rw [he]
    exact h.independent.comp e hinj
  apply no_factored_remainder hc hi (fun i => φ (x i * z s * x s))
    (fun j => φ (y s * x j * x s)) (x s)
  intro i j hij
  have his : (i : J) ≠ s := (mem_erase.mp i.property).1
  have hjs : (j : J) ≠ s := (mem_erase.mp j.property).1
  have hne : (i : J) ≠ (j : J) := fun he => hij (Subtype.ext he)
  apply h.missing_product hd s hs hy hz his hjs hne
  apply h.in_first hd hsep
  · exact h.missing_perp hne (hy j hjs) (hz i his) (hz j hjs)
  · exact h.swap23.missing_perp hne (hz j hjs) (hy i his) (hy j hjs)

end Lists

#print axioms no_factored_remainder
#print axioms Lists.missing_impossible

end BinarySubrank
