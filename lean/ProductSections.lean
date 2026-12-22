import ProductProjection

/-!
# Dimension estimates at two hyperplane sections

Here S and T are the images of the two series in the relevant residue
field. Their dimensions and the bound from the kernel of evaluation
are the inputs from geometry. In the first estimate the residue field
is allowed to be infinite over the parameter field.
-/

namespace ProductSpaces

open Module Submodule

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem first_section
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥ ∨ F = ⊤)
    (S T : Submodule K E) [FiniteDimensional K S] [FiniteDimensional K T]
    {s γ : ℕ} (hs : 2 ≤ s) (hS : finrank K S + 1 = s)
    (hT : γ + 1 < finrank K T)
    (hr : finrank K (S * T) + 1 ≤ s + γ) :
    S * T = ⊤ ∧ FiniteDimensional K E ∧ finrank K E + 1 ≤ s + γ := by
  have h₁ : S ≠ ⊥ := by
    intro h
    rw [h] at hS
    simp at hS
    omega
  have h₂ : T ≠ ⊥ := by
    intro h
    rw [h] at hT
    simp at hT
  have he : S*T = ⊤ := by
    by_contra hn
    have h := product_lower hp S T h₁ h₂ hn
    omega
  have ht := finite_product S T
  rw [he] at hr ht
  refine ⟨he,Module.Finite.of_surjective (⊤ : Submodule K E).subtype
    (fun x => ⟨⟨x,trivial⟩,rfl⟩),?_⟩
  rwa [finrank_top] at hr

theorem second_section [FiniteDimensional K E]
    (hp : ∀ F : IntermediateField K E, F = ⊥ ∨ F = ⊤)
    (S T : Submodule K E) {t γ : ℕ}
    (hS : S ≠ ⊥) (hd : finrank K E ≤ finrank K S + γ)
    (hT : finrank K T + 1 = t) (ht : γ + 2 ≤ t)
    (hr : finrank K (S * T) + 1 ≤ t + γ) :
    S * T = ⊤ ∧ finrank K E + 1 ≤ t + γ := by
  have h₂ : T ≠ ⊥ := by
    intro h
    rw [h] at hT
    simp at hT
    omega
  have hf := cauchy_davenport hp S T hS h₂
  have hle : finrank K E ≤ finrank K (S * T) := by omega
  have he : S*T = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top]
    exact hle)
  exact ⟨he, by omega⟩

/-- Nonspeciality and codimension from the degree bound, Riemann–Roch
and the product inequality for the dualizing sheaf. -/
theorem dimension_complete {s d γ g h₀ h₁ : ℕ}
    (hs : γ + 2 ≤ s) (hd : d + 1 ≤ s + γ) (hv : s ≤ h₀)
    (hRR : h₀ + g = h₁ + d + 1)
    (hdual : 0 < h₁ → h₀ + h₁ ≤ g + 1) :
    h₁ = 0 ∧ g ≤ γ ∧ h₀ - s ≤ γ - g ∧ 2*g + 1 ≤ d := by
  by_cases h : 0 < h₁
  · have := hdual h
    omega
  · omega

/-- The codimension of the products is at most each of the two
individual codimensions. -/
theorem codimension_product {s t d e γ g : ℕ}
    (hs : d + 1 ≤ s + γ) (ht : e + 1 ≤ t + γ)
    (hfull : s + t + γ + g ≤ d + e + 2) :
    d + e + 2 - (s + t + γ + g) ≤
      min (d + 1 - (g + s)) (e + 1 - (g + t)) ∧
    (d + 1 = g + s ∨ e + 1 = g + t → d + e + 2 = s + t + γ + g) := by
  omega

#print axioms first_section
#print axioms second_section
#print axioms dimension_complete
#print axioms codimension_product

end ProductSpaces
