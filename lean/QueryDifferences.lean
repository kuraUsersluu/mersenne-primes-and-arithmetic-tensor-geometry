import PairLaws

/-!
# Recovering the nonzero flag by query differences

Doubling the sum over unordered pairs permits a formula using two
unrestricted finite sums. Only the probes vary, all other positions
cancel in each difference.
-/

namespace Zhou

open Finset

variable {α Ω J : Type} [Fintype α] [DecidableEq α]

noncomputable def flagValue (x : Option α) : ℝ := if nonzero x then 1 else 0

theorem sum_matches (x : Option α) : ∑ t : α, matchAt t x = flagValue x := by
  cases x <;> simp [matchAt, flagValue, nonzero]

theorem quadratic_identity (x : Option α) :
    ∑ t : α, ∑ r : α, (matchAt t x - matchAt r x)^2 =
      (2 * ((Fintype.card α : ℝ) - 1)) * flagValue x := by
  have hsq (t : α) : matchAt t x ^ 2 = matchAt t x := by
    simp only [matchAt]
    split <;> norm_num
  have hf : flagValue x ^ 2 = flagValue x := by
    simp only [flagValue]
    split <;> norm_num
  simp only [sub_sq, hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_matches,
    sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
  nlinarith

theorem linear_identity (x : Option α) (r : α) (hr : x ≠ some r) :
    ∑ t : α, (matchAt t x - matchAt r x) = flagValue x := by
  rw [sum_sub_distrib, sum_matches]
  simp [matchAt, hr]

namespace Degree

variable {y : J → Ω → ℝ} {c : Ω → Option α}

/-- One probe per nonzero class with a common outside contribution. -/
theorem of_differences (l : α → J)
    (h : ∀ t r x, y (l t) x - y (l r) x =
      matchAt t (c x) - matchAt r (c x)) (hm : 2 ≤ Fintype.card α) :
    Degree y 2 (fun x => flagValue (c x)) := by
  let K := 2 * ((Fintype.card α : ℝ) - 1)
  have hK : K ≠ 0 := by
    have hc : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hm
    dsimp [K]
    linarith
  have he : (fun x => flagValue (c x)) =
      (fun x => K⁻¹ * ∑ t : α, ∑ r : α, (y (l t) x - y (l r) x) ^ 2) := by
    funext x
    simp only [h, quadratic_identity]
    exact (inv_mul_cancel_left₀ hK _).symm
  rw [he]
  apply scale
  apply sum
  intro t _
  apply sum
  intro r _
  have hd := sub (input y (l t)) (input y (l r))
  simpa only [sq] using mul hd hd

theorem of_exclusion (l : α → J)
    (h : ∀ t r x, y (l t) x - y (l r) x =
      matchAt t (c x) - matchAt r (c x)) (r : α) (hr : ∀ x, c x ≠ some r) :
    Degree y 1 (fun x => flagValue (c x)) := by
  have he : (fun x => flagValue (c x)) =
      (fun x => ∑ t : α, (y (l t) x - y (l r) x)) := by
    funext x
    simp only [h]
    exact (linear_identity _ _ (hr x)).symm
  rw [he]
  exact sum univ fun t _ => sub (input y (l t)) (input y (l r))

/-- Any Boolean approximant lifts by substitution preserving its
error bound. Degree cost is 2 for differences, 1 for exclusions. -/
theorem lift_bits {I : Type} (b : Ω → I → Bool)
    (cost : ℕ) (h : ∀ i, Degree y cost (fun x => bit i (b x)))
    {r : ℕ} {P F : (I → Bool) → ℝ} (hp : Degree bit r P)
    {E : ℝ} (he : ∀ x, |P x - F x| ≤ E) :
    Degree y (r * cost) (fun x => P (b x)) ∧ ∀ x, |P (b x) - F (b x)| ≤ E :=
  ⟨(hp.pullback b).substitute h, fun x => he (b x)⟩

end Degree

#print axioms Degree.of_differences
#print axioms Degree.of_exclusion
#print axioms Degree.lift_bits

end Zhou
