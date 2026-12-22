import HullPencils
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functionals on a binary plane

A family of linear forms on a plane having a common nonzero kernel
vector has at most one nonzero member up to equality. The array lemma
supplies this kernel vector in our application.
-/

namespace BinaryHull

open Module Submodule
local notation "K" => ZMod 2
variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {ι : Type} [Fintype ι]

theorem binary_line {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V)
    [FiniteDimensional K S] (hs : finrank K S = 1) {a b : V} (ha : a ∈ S)
    (ha0 : a ≠ 0) (hb : b ∈ S) : b = 0 ∨ b = a := by
  have he : span K {a} = S :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr ha)
      ((finrank_span_singleton ha0).trans hs.symm)
  rw [← he] at hb
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  rcases (show ∀ x : K, x = 0 ∨ x = 1 by decide) c with rfl|rfl
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

theorem row_forms (p : ι → ι → W) (q : ι → W →ₗ[K] K)
    (hc : 4 ≤ Fintype.card ι) (hw : finrank K W = 2)
    (hs : ∀ i j, p i j = p j i)
    (hz : ∀ i, span K {w | ∃ j, j ≠ i ∧ p i j = w} = ⊤)
    (hd : ∀ i h, i ≠ h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → q i (p j k) = q j (p i k))
    (l : ι) (hl : q l ≠ 0) (r : ι) : q r = 0 ∨ q r = q l := by
  have hq : finrank K (span K (Set.range q)) ≤ 2 := by
    have hh : finrank K (Dual K W) = 2 := Subspace.dual_finrank_eq.trans hw
    exact (finrank_le _).trans hh.le
  obtain ⟨w,hw0,hz'⟩ := pencil_common_kernel p q hc hw hq hs
    (fun i _ => hz i) (fun i h hi _ => hd i h hi) ht
  let A := span K {w}
  have ha : finrank K A = 1 := finrank_span_singleton hw0
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have hh (i : ι) : q i ∈ A.dualAnnihilator := by
    rw [mem_dualAnnihilator]
    intro v hv
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
    rw [map_smul,hz',smul_zero]
  exact binary_line A.dualAnnihilator (by omega) (hh l) hl (hh r)

#print axioms binary_line
#print axioms row_forms

end BinaryHull
