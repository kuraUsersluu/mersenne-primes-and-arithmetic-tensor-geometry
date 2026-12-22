import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite probability laws and polynomial tests

The inputs are functions on a set of states. Starting with arbitrary real
constants, addition preserves the degree bound and multiplication by one
input costs one degree. This gives precisely finite sums of scalar multiples
of monomials, with repeated inputs allowed. No finiteness assumption is
imposed on the menu of inputs.
-/

namespace Zhou

open Finset

variable {Ω Γ I J : Type}

inductive Degree (x : I → Ω → ℝ) : ℕ → (Ω → ℝ) → Prop where
  | const {d} (a : ℝ) : Degree x d (fun _ => a)
  | add {d f g} : Degree x d f → Degree x d g → Degree x d (fun u => f u + g u)
  | step {d f} (i : I) : Degree x d f → Degree x (d+1) (fun u => x i u * f u)

namespace Degree

variable {x : I → Ω → ℝ} {d e : ℕ} {f g : Ω → ℝ}

theorem input (x : I → Ω → ℝ) (i : I) : Degree x 1 (x i) := by
  simpa only [mul_one, Nat.zero_add] using (step i (const (d := 0) (x := x) 1))

theorem mono (h : Degree x d f) (hle : d ≤ e) : Degree x e f := by
  induction h generalizing e with
  | const a => exact const a
  | add _ _ ih jh => exact add (ih hle) (jh hle)
  | step i _ ih =>
    cases e with
    | zero => omega
    | succ e => exact step i (ih (Nat.le_of_succ_le_succ hle))

theorem scale (a : ℝ) (h : Degree x d f) : Degree x d (fun u => a * f u) := by
  induction h with
  | const b => exact const (a*b)
  | add _ _ ih jh => simpa only [mul_add] using add ih jh
  | step i _ ih => simpa only [mul_left_comm a (x i _)] using step i ih

theorem sub (h : Degree x d f) (k : Degree x d g) : Degree x d (fun u => f u - g u) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using add h (scale (-1) k)

theorem mul (h : Degree x d f) (k : Degree x e g) :
    Degree x (d+e) (fun u => f u * g u) := by
  induction h with
  | const a => simpa only [zero_add] using
      (scale a k).mono (show e ≤ _ + e from Nat.le_add_left e _)
  | add _ _ ih jh => simpa only [add_mul] using add ih jh
  | step i _ ih => simpa only [Nat.succ_add, mul_assoc] using step i ih

theorem sum (s : Finset J) {F : J → Ω → ℝ} (h : ∀ j ∈ s, Degree x d (F j)) :
    Degree x d (fun u => ∑ j ∈ s, F j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (d := d) 0)
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact add (h j (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))

theorem prod (s : Finset J) {F : J → Ω → ℝ} {n : J → ℕ}
    (h : ∀ j ∈ s, Degree x (n j) (F j)) :
    Degree x (∑ j ∈ s, n j) (fun u => ∏ j ∈ s, F j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (d := 0) 1)
  | @insert j s hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    exact mul (h j (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))

theorem pullback (h : Degree x d f) (σ : Γ → Ω) :
    Degree (fun i u => x i (σ u)) d (fun u => f (σ u)) := by
  induction h with
  | const a => exact const a
  | add _ _ ih jh => exact add ih jh
  | step i _ ih => exact step i ih

theorem substitute {y : J → Ω → ℝ} (h : Degree x d f)
    (hx : ∀ i, Degree y e (x i)) : Degree y (d*e) f := by
  induction h with
  | const a => exact const a
  | add _ _ ih jh => exact add ih jh
  | @step d f i _ ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact mul (hx i) ih

end Degree

/-- Probability on a finite type, allowing zero weights. -/
structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1

namespace Law

variable [Fintype Ω] [Fintype Γ]

noncomputable def avg (w : Law Ω) (f : Ω → ℝ) := ∑ u, w.mass u * f u

@[simp] theorem avg_const (w : Law Ω) (a : ℝ) : w.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, w.total, one_mul]

theorem avg_add (w : Law Ω) (f g : Ω → ℝ) :
    w.avg (fun x => f x + g x) = w.avg f + w.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_scale (w : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    w.avg (fun x => a * f x) = a * w.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

theorem avg_sum (w : Law Ω) (s : Finset I) (f : I → Ω → ℝ) :
    w.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, w.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem error (w : Law Ω) (f : Ω → ℝ) (a E : ℝ)
    (h : ∀ u, 0 < w.mass u → |f u - a| ≤ E) :
    |w.avg f - a| ≤ E := by
  have h1 : w.avg f - a = ∑ u, w.mass u * (f u - a) := by
    rw [avg]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, w.total, one_mul]
  rw [h1]
  calc
    _ ≤ ∑ u, |w.mass u * (f u - a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, w.mass u * E := by
      apply sum_le_sum
      intro u _
      rw [abs_mul, abs_of_nonneg (w.nonneg u)]
      rcases (w.nonneg u).eq_or_lt with hu | hu
      · simp [← hu]
      · exact mul_le_mul_of_nonneg_left (h u hu) (w.nonneg u)
    _ = E := by rw [← sum_mul, w.total, one_mul]

noncomputable def prod (w : Law Ω) (u : Law Γ) : Law (Ω × Γ) where
  mass x := w.mass x.1 * u.mass x.2
  nonneg x := mul_nonneg (w.nonneg x.1) (u.nonneg x.2)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, u.total, mul_one, w.total]

theorem avg_prod (w : Law Ω) (u : Law Γ) (f : Ω × Γ → ℝ) :
    (w.prod u).avg f = w.avg (fun a => u.avg (fun b => f (a,b))) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

section

variable [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]

noncomputable def independent (w : ∀ i, Law (A i)) : Law (∀ i, A i) where
  mass x := ∏ i, (w i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (w i).nonneg (x i)
  total := by
    rw [← Fintype.prod_sum (fun i => (w i).mass)]
    simp only [Law.total, prod_const_one]

theorem avg_independent (w : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ) :
    (independent w).avg (fun x => ∏ i, f i (x i)) = ∏ i, (w i).avg (f i) := by
  simp only [avg, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (w i).mass a * f i a)).symm

end
end Law

#print axioms Degree.substitute
#print axioms Law.error
#print axioms Law.avg_independent

end Zhou
