import MixedEquality
import MultBinary
import MultSum

/-!
# One factor of degree 2q+3 over a finite ground field

Interpolation misses the sum of the rounded half-degrees by one.
The separation of the marked odd factor shows that this loss is exact.
-/

namespace MultProduct

open Finset Module

variable {K : Type} [Field K] [Fintype K] {ι : Type} [Fintype ι]
  {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, FiniteDimensional K (L i)] {o : ι}

theorem first_failure (ho : finrank K (L o) = 2*Fintype.card K+3)
    (hd : ∀ i, i ≠ o → finrank K (L i) ≤ 2*Fintype.card K+2) (t : ℕ) :
    (∃ (x y : Fin t → ∀ i, L i) (D : Fin t → Dual K (∀ i, L i)),
      ∀ a b c, D c (x a * y b) = if a = b ∧ b = c then 1 else 0) ↔
      t < ∑ i, (finrank K (L i) + 1) / 2 := by
  classical
  constructor
  · rintro ⟨x,y,D,h⟩
    have hu := output_upper h
    rw [Fintype.card_fin] at hu
    refine lt_of_le_of_ne hu ?_
    intro he
    have heo : finrank K (L o) = 2*(Fintype.card K+1)+1 := by omega
    obtain ⟨ξ⟩ := (output_odd_necessary h ((Fintype.card_fin _).trans he) heo).2
    have hc := Fintype.card_le_of_embedding ξ
    rw [Fintype.card_fin] at hc
    omega
  · intro ht
    let b (i : ι) := min ((finrank K (L i) + 1) / 2) (Fintype.card K + 1)
    have hc : ∑ i, (finrank K (L i) + 1) / 2 = (∑ i, b i) + 1 := by
      have he : ∀ i, (finrank K (L i) + 1) / 2 = b i + if i = o then 1 else 0 := by
        intro i
        unfold b
        split
        · subst i
          omega
        · rename_i h
          have := hd i h
          omega
      simp only [he,sum_add_distrib]
      simp
    have hl (i : ι) : ∃ (x y : Fin (b i) → L i) (D : Fin (b i) → Dual K (L i)),
        ∀ a b c, D c (x a * y b) = if a = b ∧ b = c then 1 else 0 := by
      have he : finrank K (L i) ≤ 2 * Fintype.card K + 3 := by
        by_cases h : i = o
        · exact h.symm ▸ ho.le
        · exact (hd i h).trans (by omega)
      exact (OddMultiplication.small_degree_subrank he _).mpr le_rfl
    choose x y D h using hl
    obtain ⟨u,v,F,hF⟩ := output_sum h
    have hm : t ≤ ∑ i, Fintype.card (Fin (b i)) := by
      simp only [Fintype.card_fin]
      omega
    let e := Fin.castLEEmb hm
    refine ⟨u ∘ e,v ∘ e,F ∘ e,fun i j k => ?_⟩
    simpa only [Function.comp_apply,e.injective.eq_iff] using hF (e i) (e j) (e k)

#print axioms first_failure

end MultProduct
