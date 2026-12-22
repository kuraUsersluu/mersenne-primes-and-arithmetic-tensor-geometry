import Quadrature
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Conditioning a finite product measure

The local alphabets may differ. An assignment fixes any set S of
coordinates at the values of a full vector x. For a product of functions,
conditioning evaluates the specified factors and averages all the others.
-/

namespace Zhou.Quadrature

open Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def cylinder (s : Finset I) (x : ∀ i, A i) :=
  univ.filter fun y : ∀ i, A i => ∀ i ∈ s, y i = x i

noncomputable def density (p : ∀ i, A i → K) (x : ∀ i, A i) := ∏ i, p i (x i)

theorem integrate (p f : ∀ i, A i → K) (s : Finset I) (x : ∀ i, A i) :
    (∑ y ∈ cylinder s x, density p y * ∏ i, f i (y i)) =
    ∏ i, if i ∈ s then p i (x i) * f i (x i) else ∑ z, p i z * f i z := by
  let g : ∀ i, A i → K := fun i z =>
    if i ∈ s → z = x i then p i z * f i z else 0
  have he : ∀ y : ∀ i, A i, (∏ i, g i (y i)) =
      if ∀ i ∈ s, y i = x i then density p y * ∏ i, f i (y i) else 0 := by
    intro y
    simp only [g, Fintype.prod_ite_zero, density, prod_mul_distrib]
  rw [cylinder, sum_filter]
  simp_rw [← he, ← Fintype.prod_sum g]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp [g, hi]
  · simp [g, hi]

theorem cylinder_mass (p : ∀ i, A i → K) (hp : ∀ i, ∑ z, p i z = 1)
    (s : Finset I) (x : ∀ i, A i) :
    (∑ y ∈ cylinder s x, density p y) = ∏ i, if i ∈ s then p i (x i) else 1 := by
  simpa only [prod_const_one, mul_one, hp] using integrate p (fun _ _ => 1) s x

theorem conditional (p f : ∀ i, A i → K) (hp : ∀ i, ∑ z, p i z = 1)
    (hp' : ∀ i z, p i z ≠ 0) (s : Finset I) (x : ∀ i, A i) :
    (∑ y ∈ cylinder s x, density p y * ∏ i, f i (y i)) /
      (∑ y ∈ cylinder s x, density p y) =
    (∏ i ∈ s, f i (x i)) * ∏ i ∈ univ \ s, ∑ z, p i z * f i z := by
  rw [integrate, cylinder_mass p hp, ← prod_div_distrib]
  let g := fun i => ∑ z, p i z * f i z
  have hprod : (∏ i, if i ∈ s then f i (x i) else g i) =
      (∏ i ∈ s, f i (x i)) * ∏ i ∈ univ \ s, g i := by
    rw [prod_ite]
    have h₁ : (univ.filter fun i => i ∈ s) = s := by ext; simp
    have h₂ : (univ.filter fun i => i ∉ s) = univ \ s := by ext; simp
    rw [h₁, h₂]
  rw [← hprod]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp [hi, hp' i]
  · simp [hi, g]

#print axioms integrate
#print axioms conditional

end Zhou.Quadrature
