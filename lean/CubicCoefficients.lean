import CubicLinear

/-!
# The coefficients in R uⱼ

For fixed j, take the coefficients of uⱼ and T after subtracting the part
T² + (γ + βⱼ)R. Reading these coefficients for the two orientations of an
edge produces constants ε and δ independent of j.
-/

namespace ProjectedCubic

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  {T R : L} {u : I → L} {A : I → I → K} {α β : I → K} {γ : K}

theorem expand_R (hp : Products T u A)
    (ht : ∀ i, T * u i = R + α i • u i + β i • T)
    (hs : ∀ i j, i ≠ j → A i j + A j i = γ + β i + β j)
    (i j : I) (hij : i ≠ j) :
    R * u j = T ^ 2 + (γ + β j) • R +
      ((α j - α i) * A j i - β i * α j) • u j +
      (A i j * β i + A j i * β j - α i - β i * β j) • T := by
  have hg : γ + β j = A i j + A j i - β i := by
    rw [hs i j hij]
    ring
  rw [hg]
  have h₁ := hp i j hij
  have h₂ := ht i
  have h₃ := ht j
  simp only [Algebra.smul_def, map_add, map_mul, map_sub] at h₁ h₂ h₃ ⊢
  linear_combination
    (T - algebraMap K L (α i)) * h₁ +
    (algebraMap K L (A i j) - u j) * h₂ +
    (algebraMap K L (A j i) - algebraMap K L (β i)) * h₃

variable [Fintype I]

/-- All columns have the same two offsets ε and δ. -/
theorem recover_coefficients (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A)
    (ht : ∀ i, T * u i = R + α i • u i + β i • T)
    (hs : ∀ i j, i ≠ j → A i j + A j i = γ + β i + β j) :
    ∃ ε δ : K, ∀ j, R * u j = T ^ 2 + (γ + β j) • R +
      (α j * (γ + β j) + ε) • u j + (α j + δ) • T := by
  obtain ⟨t, htT, _, htu⟩ := read_T hi
  obtain ⟨d, hd, hdt, _, _⟩ := read_columns hi
  let v (j : I) := R * u j - (T ^ 2 + (γ + β j) • R)
  let η (j : I) := d j (v j)
  let μ (j : I) := t (v j)
  have coeff (i j : I) (hij : i ≠ j) :
      η j = (α j - α i) * A j i - β i * α j ∧
      μ j = A i j * β i + A j i * β j - α i - β i * β j := by
    have hv : v j = ((α j - α i) * A j i - β i * α j) • u j +
        (A i j * β i + A j i * β j - α i - β i * β j) • T := by
      unfold v
      rw [expand_R hp ht hs i j hij]
      ring
    simp [η, μ, hv, hd, hdt, htT, htu]
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let ε := η a - α a * (γ + β a)
  let δ := μ a - α a
  have eq (j : I) : η j = α j * (γ + β j) + ε ∧ μ j = α j + δ := by
    unfold ε δ
    by_cases h : a = j
    · subst j
      constructor <;> ring
    obtain ⟨h₁, h₂⟩ := coeff a j h
    obtain ⟨h₃, h₄⟩ := coeff j a (Ne.symm h)
    constructor
    · rw [h₁, h₃]
      linear_combination (α j - α a) * hs a j h
    · rw [h₂, h₄]
      ring
  refine ⟨ε, δ, fun j => ?_⟩
  obtain ⟨i, _, hij⟩ := third hn j j
  obtain ⟨h₁, h₂⟩ := coeff i j hij
  rw [← (eq j).1, ← (eq j).2, h₁, h₂]
  exact expand_R hp ht hs i j hij

#print axioms expand_R
#print axioms recover_coefficients

end ProjectedCubic
