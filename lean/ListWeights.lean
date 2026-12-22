import ExactWeights
import Mathlib.Algebra.BigOperators.Field

/-!
# Exact laws of lists and additional coordinates

In *Simultaneous divisibility tests on short intervals of odd integers*,
Ω is the finite set of compatible integers, τ records the lists of hits,
and T contains the possible lists. For each list t the allowed alphabet
at position i is A t i. Several integers can give the same vector.

The reference mass of the list is μ t. Dividing the observed joint mass
by this number preserves its relative error, including for the empty
assignment. The finite inversion in ExactWeights allows an input of
total mass different from one. This gives a single correction over the
original integers with the same bound as for one product.
-/

namespace Zhou.Quadrature

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem scale_error {a b m ε : K} (hm : 0 < m)
    (h : |a - m * b| ≤ ε * (m * b)) : |a / m - b| ≤ ε * b := by
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = |m * (a / m - b)| := by rw [abs_mul, abs_of_pos hm]
    _ = |a - m * b| := by rw [mul_sub, mul_div_cancel₀ _ hm.ne']
    _ ≤ ε * (m * b) := h
    _ = m * (ε * b) := mul_left_comm _ _ _

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- One weight on the original sample is exact on every list together
with every assignment through degree d. The bound uses only the relative
error of the joint masses through degree 2d. -/
theorem exact_lists {T : Type} [Fintype T] [DecidableEq T]
    {A : T → I → Type} [∀ t i, Fintype (A t i)] [∀ t i, DecidableEq (A t i)]
    (τ : Ω → T) (c : ∀ t, {v // τ v = t} → ∀ i, A t i)
    (ν : Ω → K) (μ : T → K) (p : ∀ t i, A t i → K)
    (hμ : ∀ t, 0 < μ t) (h₁ : ∑ t, μ t = 1)
    (hp : ∀ t i, ∑ z, p t i z = 1) (hp' : ∀ t i z, 0 < p t i z)
    {d : ℕ} {ε : K} (hε : 0 ≤ ε)
    (h : ∀ t (r : Finset I), r.card ≤ 2*d → ∀ x : ∀ i, A t i,
      |(∑ v : {v // τ v = t} with c t v ∈ cylinder r x, ν v.val) - μ t * ∏ i ∈ r, p t i (x i)| ≤
        ε * (μ t * ∏ i ∈ r, p t i (x i)))
    (hs : (size (Fintype.card I) d : K) * ε < 1/2) :
    ∃ w : Ω → K,
      (∀ v, 0 < w v ∧ |w v - 1| ≤ (size (Fintype.card I) d : K) * ε /
        (1 - (size (Fintype.card I) d : K) * ε)) ∧
      (∀ t (r : Finset I), r.card ≤ d → ∀ x : ∀ i, A t i,
        (∑ v : {v // τ v = t} with c t v ∈ cylinder r x, ν v.val * w v.val) = μ t * ∏ i ∈ r, p t i (x i)) ∧
      (∑ v, ν v * w v) = 1 := by
  let mass := fun t (x : ∀ i, A t i) => ∑ v : {v // τ v = t} with c t v = x, ν v.val
  have hr : ∀ t, relative (p t) (fun y => mass t y / μ t) ε (2*d) := by
    intro t r hr x
    rw [← sum_div, cylinder_mass (p t) (hp t), Fintype.prod_ite_mem r (fun i => p t i (x i))]
    apply scale_error (hμ t)
    unfold mass
    rw [sum_fiberwise_eq_sum_filter]
    exact h t r hr x
  have ex := fun t => exact_marginals (p t) (fun y => mass t y / μ t) ε
    (hp t) (hp' t) hε (hr t) hs
  let u := fun t => Classical.choose (ex t)
  let w := fun v => u (τ v) (c (τ v) ⟨v, rfl⟩)
  have hw (t : T) (v : {v // τ v = t}) : w v.val = u t (c t v) := by
    rcases v with ⟨v, rfl⟩
    rfl
  have joint (t : T) (r : Finset I) (hr : r.card ≤ d) (x : ∀ i, A t i) :
      (∑ v : {v // τ v = t} with c t v ∈ cylinder r x, ν v.val * w v.val) = μ t * ∏ i ∈ r, p t i (x i) := by
    rw [← sum_fiberwise_eq_sum_filter univ (cylinder r x) (c t)]
    calc
      _ = ∑ y ∈ cylinder r x, mass t y * u t y := by
        refine sum_congr rfl ?_
        intro y _
        rw [show mass t y = ∑ v : {v // τ v = t} with c t v = y, ν v.val from rfl, sum_mul]
        refine sum_congr rfl ?_
        intro v hv
        rw [hw t v, (mem_filter.mp hv).2]
      _ = μ t * ∑ y ∈ cylinder r x, mass t y / μ t * u t y := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro y _
        rw [← mul_assoc, mul_div_cancel₀ _ (hμ t).ne']
      _ = _ := congrArg (fun a => μ t * a) ((Classical.choose_spec (ex t)).2 r hr x)
  refine ⟨w, fun v => (Classical.choose_spec (ex (τ v))).1 _, joint, ?_⟩
  rw [← Fintype.sum_fiberwise τ, ← h₁]
  refine sum_congr rfl ?_
  intro t _
  have ha (i : I) : Nonempty (A t i) := by
    by_contra hn
    have hz : (∑ z, p t i z) = 0 := sum_eq_zero fun z _ => (hn ⟨z⟩).elim
    exact one_ne_zero ((hp t i).symm.trans hz)
  simpa [cylinder] using joint t ∅ (Nat.zero_le d) (fun i => Classical.choice (ha i))

/-- An exact marginal through s+d coordinates gives the conditional
product law on d more coordinates after s are prescribed. The common
vector x specifies arbitrary assignments on the two disjoint sets. -/
theorem condition_marginals {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (c : Ω → ∀ i, A i) (ρ : Ω → K) (p : ∀ i, A i → K) (hp : ∀ i z, 0 < p i z)
    {s d : ℕ} (h : ∀ r : Finset I, r.card ≤ s+d → ∀ x : ∀ i, A i,
      (∑ v with c v ∈ cylinder r x, ρ v) = ∏ i ∈ r, p i (x i))
    {r u : Finset I} (hr : r.card ≤ s) (hu : u.card ≤ d) (hd : Disjoint r u)
    (x : ∀ i, A i) :
    0 < (∑ v with c v ∈ cylinder r x, ρ v) ∧
    (∑ v with c v ∈ cylinder r x ∧ c v ∈ cylinder u x, ρ v) /
      (∑ v with c v ∈ cylinder r x, ρ v) = ∏ i ∈ u, p i (x i) := by
  have hrs : r.card ≤ s+d := hr.trans (Nat.le_add_right _ _)
  have hru : (r ∪ u).card ≤ s+d := (card_union_le _ _).trans (Nat.add_le_add hr hu)
  have he : (univ.filter fun v => c v ∈ cylinder r x ∧ c v ∈ cylinder u x) =
      univ.filter fun v => c v ∈ cylinder (r ∪ u) x := by
    ext v
    simp only [cylinder, mem_filter, mem_univ, true_and, forall_mem_union]
  have hm : 0 < ∏ i ∈ r, p i (x i) := prod_pos fun i _ => hp i (x i)
  rw [h r hrs x, he, h _ hru x, prod_union hd]
  exact ⟨hm, mul_div_cancel_left₀ _ hm.ne'⟩

#print axioms exact_lists
#print axioms condition_marginals

end Zhou.Quadrature
