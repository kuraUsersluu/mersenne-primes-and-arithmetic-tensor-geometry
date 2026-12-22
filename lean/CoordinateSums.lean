import Quadrature
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The finite expansion of a low-degree product

A term indexed by T ⊆ S has coefficient (-1)^|T| and retains the
coordinates in S \ T. Counting with multiplicity gives exactly H_d.
-/

namespace Zhou.Quadrature

open Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

def sets (I : Type) [Fintype I] (d : ℕ) :=
  (univ : Finset I).powerset.filter fun s => s.card ≤ d

abbrev Terms (I : Type) [Fintype I] (d : ℕ) := Σ s : ↥(sets I d), ↥(s.val.powerset)

def retained {d : ℕ} (j : Terms I d) := j.1.val \ j.2.val

def size (n d : ℕ) := ∑ k ∈ range (min d n + 1), n.choose k * 2^k

instance terms_nonempty (I : Type) [Fintype I] (d : ℕ) : Nonempty (Terms I d) :=
  ⟨⟨⟨∅, by simp [sets]⟩, ⟨∅, by simp⟩⟩⟩

theorem retained_card {d : ℕ} (a : Terms I d) : (retained a).card ≤ d :=
  (card_le_card sdiff_subset).trans (mem_filter.mp a.1.property).2

omit [DecidableEq I] in
theorem terms_card (I : Type) [Fintype I] (d : ℕ) :
    Fintype.card (Terms I d) = size (Fintype.card I) d := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, card_powerset]
  rw [sum_coe_sort (sets I d) (fun s => 2^s.card), sets, sum_filter, sum_powerset, size]
  simp only [sum_powersetCard _ _ (fun n => if n ≤ d then 2^n else 0), card_univ, smul_eq_mul]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  have e : (range (Fintype.card I + 1)).filter (fun i => i ≤ d) =
      range (min d (Fintype.card I) + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [e]

theorem component (u v : I → K) (s : Finset I) :
    (∑ t ∈ s.powerset, (-1:K) ^ t.card *
      ((∏ i ∈ s \ t, u i) * (∏ i ∈ univ \ (s \ t), v i))) =
      (∏ i ∈ s, (u i - v i)) * ∏ i ∈ univ \ s, v i := by
  rw [prod_sub, sum_mul]
  apply sum_congr rfl
  intro t ht
  have h := mem_powerset.mp ht
  have he : univ \ (s \ t) = t ∪ (univ \ s) := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    by_cases ht : i ∈ t
    · simp [ht]
    · simp [ht]
  have hd : Disjoint t (univ \ s) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 (h hx)
  rw [he, prod_union hd]
  ring

theorem expansion (d : ℕ) (u v : I → K) (r : Finset I) (hr : r.card ≤ d)
    (hs : ∀ i ∉ r, u i = v i) :
    (∑ j : Terms I d, (-1:K) ^ j.2.val.card *
      ((∏ i ∈ retained j, u i) * (∏ i ∈ univ \ retained j, v i))) =
    ∏ i, u i := by
  rw [Fintype.sum_sigma]
  have hcomp (s : ↥(sets I d)) :
      (∑ t : ↥s.val.powerset, (-1:K) ^ t.val.card *
        ((∏ i ∈ s.val \ t.val, u i) * (∏ i ∈ univ \ (s.val \ t.val), v i))) =
        (∏ i ∈ s.val, (u i - v i)) * ∏ i ∈ univ \ s.val, v i := by
    rw [← component]
    exact sum_coe_sort s.val.powerset (fun t => (-1:K) ^ t.card *
      ((∏ i ∈ s.val \ t, u i) * (∏ i ∈ univ \ (s.val \ t), v i)))
  simp only [retained, hcomp]
  rw [sum_coe_sort _ (fun s => (∏ i ∈ s, (u i - v i)) * ∏ i ∈ univ \ s, v i)]
  have hall := prod_add (fun i => u i - v i) v (univ : Finset I)
  simp only [sub_add_cancel] at hall
  rw [hall]
  apply sum_subset (filter_subset _ _)
  intro s hs₁ hs₂
  have ns : ¬ s ⊆ r := fun h => hs₂ (mem_filter.mpr ⟨hs₁, (card_le_card h).trans hr⟩)
  obtain ⟨i, hi, hin⟩ := not_subset.mp ns
  rw [prod_eq_zero hi (sub_eq_zero.mpr (hs i hin)), zero_mul]

#print axioms terms_card
#print axioms expansion

end Zhou.Quadrature
