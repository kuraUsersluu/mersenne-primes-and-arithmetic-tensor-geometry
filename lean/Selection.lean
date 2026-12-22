import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One step of the lower barrier in the paper on shifts

The old eigenvalue gaps are t i and the new ones are s i = t i - δ.
All coordinates of the candidate rows are taken in an eigenbasis.
Only the diagonal second moments of these rows enter the selection.
The matrix inverse formula and the iteration are outside this file.
-/

namespace Zhou.Selection

open Finset

variable {I J : Type} [Fintype I] [Fintype J] {δ : ℝ}

/-- The old potential bound leaves every gap positive after the shift. -/
theorem shift_positive (t : I → ℝ) (hδ : 0 < δ) (ht : ∀ i, 0 < t i)
    (hΦ : (∑ i, 1 / t i) ≤ (1 - δ) / δ) (i : I) :
    0 < t i - δ := by
  have hi : 1 / t i ≤ ∑ j, 1 / t j :=
    single_le_sum (fun j _ => (one_div_pos.mpr (ht j)).le) (mem_univ i)
  apply sub_pos.mpr
  apply lt_of_one_div_lt_one_div (ht i)
  exact (hi.trans hΦ).trans_lt (div_lt_div_of_pos_right (sub_lt_self _ hδ) hδ)

-- The difference between the two sides is a weighted square.
private theorem barrier_term (s δ Δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) :
    (1 / δ + 2 * Δ) * (1 / s - 1 / (s + δ)) -
      δ * Δ ^ 2 * (1 / (s + δ)) ≤ (1 / s) ^ 2 := by
  have hp := add_pos hs hδ
  rw [← sub_nonneg]
  calc
    0 ≤ δ / (s + δ) * (1 / s - Δ) ^ 2 :=
      mul_nonneg (div_nonneg hδ.le hp.le) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- For any finite list of positive shifted gaps, the increase in the
potential times one plus the new potential is at most the trace of M⁻². -/
theorem barrier (s : I → ℝ) (hδ : 0 < δ) (hs : ∀ i, 0 < s i)
    (hΦ : (∑ i, 1 / (s i + δ)) ≤ (1 - δ) / δ) :
    ((∑ i, 1 / s i) - ∑ i, 1 / (s i + δ)) * (1 + ∑ i, 1 / s i) ≤
      ∑ i, (1 / s i) ^ 2 := by
  let Φ := ∑ i, 1 / (s i + δ)
  let Δ := (∑ i, 1 / s i) - Φ
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (sum_le_sum fun i _ =>
    one_div_le_one_div_of_le (hs i) (le_add_of_nonneg_right hδ.le))
  have h₁ : 0 ≤ 1 / δ - 1 - Φ := by
    rw [sub_div, div_self hδ.ne'] at hΦ
    exact sub_nonneg.mpr hΦ
  have h₂ : 0 ≤ 1 - δ * Φ := by
    have hp : Φ * δ ≤ 1 - δ := (le_div_iff₀ hδ).mp hΦ
    linarith only [hp, hδ]
  have he : (∑ i, 1 / s i) = Δ + Φ := (sub_add_cancel _ _).symm
  change Δ * (1 + ∑ i, 1 / s i) ≤ _
  calc
    _ ≤ (1 / δ + 2 * Δ) * Δ - δ * Δ ^ 2 * Φ := by
      rw [he]
      linarith only [mul_nonneg hΔ h₁, mul_nonneg (sq_nonneg Δ) h₂]
    _ ≤ _ := by
      have h := sum_le_sum (s := univ) (fun i _ => barrier_term (s i) δ Δ (hs i) hδ)
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib] at h
      exact h

/-- A diagonal quadratic form evaluated on one row. -/
noncomputable def form (u f : I → ℝ) : ℝ := ∑ i, (u i) ^ 2 * f i

/-- The mean of any diagonal quadratic form equals its trace. -/
theorem average_form (ν : J → ℝ) (u : J → I → ℝ)
    (hu : ∀ i, ∑ j, ν j * (u j i) ^ 2 = 1) (f : I → ℝ) :
    (∑ j, ν j * form (u j) f) = ∑ i, f i := by
  simp only [form, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hu, one_mul]

private theorem supported_choice (ν f g : J → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (hm : ∑ j, ν j = 1) (h : (∑ j, ν j * f j) ≤ ∑ j, ν j * g j) :
    ∃ j, 0 < ν j ∧ f j ≤ g j := by
  by_contra hn
  have bad (j : J) (hj : 0 < ν j) : g j < f j :=
    lt_of_not_ge fun hj' => hn ⟨j, hj, hj'⟩
  apply (not_lt.mpr h)
  apply sum_lt_sum
  · intro j _
    rcases (hν j).eq_or_lt with hz | hp
    · simp [← hz]
    · exact (mul_lt_mul_of_pos_left (bad j hp) hp).le
  · have hp : 0 < ∑ j, ν j := hm.symm ▸ zero_lt_one
    obtain ⟨j, hj, hv⟩ := (sum_pos_iff_of_nonneg (fun j _ => hν j)).mp hp
    exact ⟨j, hj, mul_lt_mul_of_pos_left (bad j hv) hv⟩

/-- A row in the support satisfies the selection inequality and the
corresponding scalar trace bound after the rank-one update. -/
theorem select_row (s : I → ℝ) (hδ : 0 < δ) (hs : ∀ i, 0 < s i)
    (hΦ : (∑ i, 1 / (s i + δ)) ≤ (1 - δ) / δ)
    (ν : J → ℝ) (u : J → I → ℝ) (hν : ∀ j, 0 ≤ ν j) (hm : ∑ j, ν j = 1)
    (hu : ∀ i, ∑ j, ν j * (u j i) ^ 2 = 1) :
    let Δ := (∑ i, 1 / s i) - ∑ i, 1 / (s i + δ)
    let a := fun j => form (u j) (fun i => 1 / s i)
    let b := fun j => form (u j) (fun i => (1 / s i) ^ 2)
    ∃ j, 0 < ν j ∧ Δ * (1 + a j) ≤ b j ∧
      (∑ i, 1 / s i) - b j / (1 + a j) ≤ ∑ i, 1 / (s i + δ) := by
  intro Δ a b
  have ha : (∑ j, ν j * a j) = ∑ i, 1 / s i := average_form ν u hu _
  have hb : (∑ j, ν j * b j) = ∑ i, (1 / s i) ^ 2 := average_form ν u hu _
  have hav : (∑ j, ν j * (Δ * (1 + a j))) ≤ ∑ j, ν j * b j := by
    calc
      _ = Δ * ∑ j, (ν j + ν j * a j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        rw [sum_add_distrib, hm, ha, hb]
        exact barrier s hδ hs hΦ
  obtain ⟨j, hj, hrow⟩ := supported_choice ν (fun j => Δ * (1 + a j)) b hν hm hav
  refine ⟨j, hj, hrow, ?_⟩
  have hden : 0 < 1 + a j := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (one_div_pos.mpr (hs i)).le)
  have h : Δ ≤ b j / (1 + a j) := (le_div_iff₀ hden).mpr hrow
  exact sub_le_comm.mp h

#print axioms shift_positive
#print axioms barrier
#print axioms average_form
#print axioms select_row

end Zhou.Selection
