import CoordinateMeans
import CoordinateSums

/-!
# Exact probability on all small sets of coordinates

This is the finite inversion lemma in the paper on shifts. It applies to
arbitrary finite alphabets, to real or rational weights, and also to a
signed input ν. A single multiplier gives the exact integral of every
sum of products, each product using at most d coordinates.
-/

namespace Zhou.Quadrature

open Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {d : ℕ}

def restriction (j : Terms I d) (x : ∀ i, A i) (i : I) : Option (A i) :=
  if i ∈ retained j then some (x i) else none

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem same_restriction (j : Terms I d) (x y : ∀ i, A i) :
    restriction j y = restriction j x ↔ ∀ i ∈ retained j, y i = x i := by
  constructor
  · intro h i hi
    simpa [restriction, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ retained j
    · simp [restriction, hi, h i hi]
    · simp [restriction, hi]

theorem key_cell (j : Terms I d) (x : ∀ i, A i) :
    cell restriction j (restriction j x) = cylinder (retained j) x := by
  ext
  simp only [cell, cylinder, mem_filter, same_restriction]

theorem two_keys (j k : Terms I d) (x : ∀ i, A i) :
    ((cell restriction j (restriction j x)).filter fun y =>
        restriction k y = restriction k x) = cylinder (retained j ∪ retained k) x := by
  ext
  simp only [cell, cylinder, mem_filter, same_restriction, mem_univ, true_and, forall_mem_union]

noncomputable def sign (K : Type) [Field K] {d : ℕ} (j : Terms I d) : K := (-1) ^ j.2.val.card

theorem reproduce (p f : ∀ i, A i → K) (hp : ∀ i, ∑ z, p i z = 1)
    (hp' : ∀ i z, p i z ≠ 0) (r : Finset I) (hr : r.card ≤ d)
    (hf : ∀ i ∉ r, ∀ z, f i z = 1) :
    assemble restriction (sign K (I := I) (d := d))
      (mean restriction (density p) (density p) (fun x => ∏ i, f i (x i))) =
      (fun x => ∏ i, f i (x i)) := by
  funext x
  simp only [assemble, sign, mean, key_cell, conditional p f hp hp']
  apply expansion d _ _ r hr
  intro i hi
  simp only [hf i hi, mul_one, hp]

variable [LinearOrder K] [IsStrictOrderedRing K] (p : ∀ i, A i → K)
  (ν : (∀ i, A i) → K) (ε : K)

def relative (d : ℕ) : Prop := ∀ s : Finset I, s.card ≤ d → ∀ x : ∀ i, A i,
  |(∑ y ∈ cylinder s x, ν y) - ∑ y ∈ cylinder s x, density p y| ≤
    ε * ∑ y ∈ cylinder s x, density p y

theorem relative_pairs (h : relative p ν ε (2*d)) :
    pairError (restriction (A := A) (d := d)) (density p) ν ε := by
  intro j z k t
  by_cases hn : ((cell restriction j z).filter fun y => restriction k y = t).Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨hxj, rfl⟩ := mem_filter.mp hx
    obtain ⟨_, rfl⟩ := mem_filter.mp hxj
    rw [two_keys, sum_sub_distrib]
    apply h
    have h₁ := retained_card j
    have h₂ := retained_card k
    have h₃ := card_union_le (retained j) (retained k)
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The same w works for every product of local tests, without any
sign or size assumption on the test functions. -/
theorem exact_products (hp : ∀ i, ∑ z, p i z = 1) (hp' : ∀ i z, 0 < p i z)
    (hε : 0 ≤ ε) (h : relative p ν ε (2*d))
    (hs : (size (Fintype.card I) d : K) * ε < 1/2) :
    ∃ w : (∀ i, A i) → K,
      (∀ x, 0 < w x ∧ |w x - 1| ≤ (size (Fintype.card I) d : K) * ε /
        (1 - (size (Fintype.card I) d : K) * ε)) ∧
      ∀ (r : Finset I), r.card ≤ d → ∀ f : ∀ i, A i → K,
        (∀ i ∉ r, ∀ z, f i z = 1) →
        (∑ x, ν x * w x * ∏ i, f i (x i)) = ∑ x, density p x * ∏ i, f i (x i) := by
  rw [← terms_card] at hs ⊢
  obtain ⟨w, hw, he⟩ := weights restriction (density p) ν (sign K)
    (fun x => (prod_pos (fun i _ => hp' i (x i))).le)
    hε (relative_pairs p ν ε h) (fun j => by simp [sign, abs_pow]) hs
  exact ⟨w, hw, fun r hr f hf => he _ (reproduce p f hp (fun i z => (hp' i z).ne') r hr hf)⟩

/-- In particular all specified marginal probabilities through degree d
become exact. The empty assignment includes normalization. -/
theorem exact_marginals (hp : ∀ i, ∑ z, p i z = 1) (hp' : ∀ i z, 0 < p i z)
    (hε : 0 ≤ ε) (h : relative p ν ε (2*d))
    (hs : (size (Fintype.card I) d : K) * ε < 1/2) :
    ∃ w : (∀ i, A i) → K,
      (∀ x, 0 < w x ∧ |w x - 1| ≤ (size (Fintype.card I) d : K) * ε /
        (1 - (size (Fintype.card I) d : K) * ε)) ∧
      ∀ r : Finset I, r.card ≤ d → ∀ x : ∀ i, A i,
        (∑ y ∈ cylinder r x, ν y * w y) = ∏ i ∈ r, p i (x i) := by
  obtain ⟨w, hw, he⟩ := exact_products p ν ε hp hp' hε h hs
  refine ⟨w, hw, ?_⟩
  intro r hr x
  let f := fun (i : I) (z : A i) => if i ∈ r then (if z = x i then (1:K) else 0) else 1
  have hf (y : ∀ i, A i) :
      (∏ i, f i (y i)) = if ∀ i ∈ r, y i = x i then (1:K) else 0 := by
    unfold f
    rw [Fintype.prod_ite_mem r (fun i => if y i = x i then (1:K) else 0), prod_boole]
    by_cases hxy : ∀ i ∈ r, y i = x i
    · rw [if_pos hxy, if_pos hxy]
    · rw [if_neg hxy, if_neg hxy]
  have eqn := he r hr f (fun i hi z => by simp [f, hi])
  have hmass := cylinder_mass p hp r x
  rw [Fintype.prod_ite_mem r (fun i => p i (x i))] at hmass
  rw [← hmass]
  simp only [cylinder, sum_filter]
  simpa only [hf, mul_ite, mul_one, mul_zero] using eqn

#print axioms relative_pairs
#print axioms reproduce
#print axioms exact_products
#print axioms exact_marginals

end Zhou.Quadrature
