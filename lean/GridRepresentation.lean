import GridModel
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomials in the original match counts

Representability is imposed only on legal targets. Every operation below
constructs a polynomial in a finite list of probes, through the constructors
of Degree. Polynomials may have rational coefficients.
-/

namespace GridBlock

open Finset Polynomial

variable {U : Finset ℕ} {L : ℕ → ℕ} {d e : ℕ} {f g : (ℕ → ℕ) → ℚ}

theorem Degree.mono (hf : Degree U L d f) (h : d ≤ e) : Degree U L e f := by
  induction hf generalizing e with
  | const a => exact .const a
  | add _ _ ih jh => exact .add (ih h) (jh h)
  | step hu a _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .step hu a (ih (Nat.le_of_succ_le_succ h))

theorem Degree.scale (hf : Degree U L d f) (r : ℚ) :
    Degree U L d (fun x => r * f x) := by
  induction hf with
  | const a => exact .const (r*a)
  | add _ _ ih jh => simpa only [mul_add] using Degree.add ih jh
  | step hu a _ ih =>
    simp_rw [mul_left_comm r]
    exact .step hu a ih

theorem Degree.mul (hf : Degree U L d f) (hg : Degree U L e g) :
    Degree U L (d+e) (fun x => f x * g x) := by
  induction hf with
  | const a => exact (hg.scale a).mono (by omega)
  | add _ _ ih jh => simpa only [add_mul] using Degree.add ih jh
  | step hu a _ ih =>
    rw [Nat.succ_add]
    simp_rw [mul_assoc]
    exact .step hu a ih

def Represents (U : Finset ℕ) (L : ℕ → ℕ) (d : ℕ) (g : (ℕ → ℕ) → ℚ) : Prop :=
  ∃ f, Degree U L d f ∧ ∀ x, Legal U L x → f x = g x

namespace Represents

theorem of_degree (hf : Degree U L d f) : Represents U L d f :=
  ⟨f, hf, fun _ _ => rfl⟩

theorem const (c : ℚ) : Represents U L d (fun _ => c) :=
  of_degree (.const c)

theorem probe {u : ℕ → ℕ} (hu : Probe U L u) : Represents U L 1 (answers U u) := by
  simpa only [add_zero, mul_one] using
    (of_degree (Degree.step hu 0 (.const (d := 0) 1)))

theorem congr (hf : Represents U L d f) (h : ∀ x, Legal U L x → f x = g x) :
    Represents U L d g := by
  obtain ⟨f',hf',he⟩ := hf
  exact ⟨f',hf',fun x hx => (he x hx).trans (h x hx)⟩

theorem mono (hf : Represents U L d f) (h : d ≤ e) :
    Represents U L e f := by
  obtain ⟨f',hf',he⟩ := hf
  exact ⟨f',hf'.mono h,he⟩

theorem add (hf : Represents U L d f) (hg : Represents U L d g) :
    Represents U L d (fun x => f x + g x) := by
  obtain ⟨f',hf',he⟩ := hf
  obtain ⟨g',hg',he'⟩ := hg
  exact ⟨_,hf'.add hg',fun x hx => congrArg₂ (· + ·) (he x hx) (he' x hx)⟩

theorem scale (hf : Represents U L d f) (r : ℚ) :
    Represents U L d (fun x => r * f x) := by
  obtain ⟨f',hf',he⟩ := hf
  exact ⟨_,hf'.scale r,fun x hx => congrArg (r * ·) (he x hx)⟩

theorem sub (hf : Represents U L d f) (hg : Represents U L d g) :
    Represents U L d (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.scale (-1))

theorem mul (hf : Represents U L d f) (hg : Represents U L e g) :
    Represents U L (d+e) (fun x => f x * g x) := by
  obtain ⟨f',hf',he⟩ := hf
  obtain ⟨g',hg',he'⟩ := hg
  exact ⟨_,hf'.mul hg',fun x hx => congrArg₂ (· * ·) (he x hx) (he' x hx)⟩

theorem pow (hf : Represents U L d f) (n : ℕ) :
    Represents U L (d*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow_zero]; exact const 1
  | succ n ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hf

theorem sum {α : Type} (S : Finset α) (F : α → (ℕ → ℕ) → ℚ)
    (h : ∀ i ∈ S, Represents U L d (F i)) :
    Represents U L d (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem polynomial (hf : Represents U L d f) (P : ℚ[X]) :
    Represents U L (d*P.natDegree) (fun x => P.eval (f x)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply sum
  intro i hi
  exact ((hf.pow i).scale _).mono (Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hi)))

end Represents

#print axioms Degree.mul
#print axioms Represents.polynomial

end GridBlock
