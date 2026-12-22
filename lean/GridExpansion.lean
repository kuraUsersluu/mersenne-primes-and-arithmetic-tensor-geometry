import GridModel
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Squarefree expansions on the free coordinates

The flag of a coordinate is one when its target is nonzero. We expand
a power of a weighted sum of flags and any function of the hit count.
-/

namespace GridBlock

open Finset

def flag (i : ℕ) (x : ℕ → ℕ) : ℚ := if x i = 0 then 0 else 1

def monomial (S : Finset ℕ) (x : ℕ → ℕ) : ℚ := ∏ i ∈ S, flag i x

def weighted (S : Finset ℕ) (w : ℕ → ℚ) (x : ℕ → ℕ) : ℚ :=
  ∑ i ∈ S, w i * flag i x

private theorem prod_flag_image {α : Type} [Fintype α] (f : α → ℕ) (x : ℕ → ℕ) :
    (∏ i, flag (f i) x) = monomial (univ.image f) x := by
  unfold monomial
  by_cases h : ∃ i, x (f i) = 0
  · obtain ⟨i, hi⟩ := h
    have hz : flag (f i) x = 0 := if_pos hi
    exact (prod_eq_zero (mem_univ i) hz).trans
      (prod_eq_zero (mem_image_of_mem f (mem_univ i)) hz).symm
  · have h1 (i : α) : flag (f i) x = 1 := if_neg (fun hi => h ⟨i, hi⟩)
    refine (prod_eq_one fun i _ => h1 i).trans (prod_eq_one ?_).symm
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact h1 i

/-- Each map from S to S chooses a summand in each factor of the power.
The image determines the monomial. The identity contributes a positive
term to the coefficient of the full monomial. -/
theorem expansion (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ i ∈ S, 0 < w i) :
    ∃ c : Finset ℕ → ℚ, 0 < c S ∧
      ∀ x, weighted S w x ^ S.card = ∑ T ∈ S.powerset, c T * monomial T x := by
  let R (f : S → S) := univ.image fun i => (f i).val
  let W (f : S → S) := ∏ i, w (f i)
  have hR : ∀ f ∈ (univ : Finset (S → S)), R f ∈ S.powerset := by
    intro f _
    apply mem_powerset.mpr
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact (f i).property
  refine ⟨fun T => ∑ f : S → S with R f = T, W f, ?_, ?_⟩
  · refine sum_pos (fun f _ => prod_pos fun i _ => hw (f i) (f i).property) ?_
    exact ⟨id, mem_filter.mpr ⟨mem_univ _, attach_image_val⟩⟩
  · intro x
    calc
      weighted S w x ^ S.card = ∏ _ : S, ∑ j : S, w j * flag j x := by
        rw [prod_const, card_univ, Fintype.card_coe, sum_coe_sort S (fun j => w j * flag j x)]
        rfl
      _ = ∑ f : S → S, W f * monomial (R f) x := by
        rw [Fintype.prod_sum (fun _ : S => fun j : S => w j * flag j x)]
        refine sum_congr rfl fun f _ => ?_
        rw [prod_mul_distrib, prod_flag_image (fun i => (f i).val) x]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hR]
        refine sum_congr rfl fun T _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

/-- Inserting a coordinate adds one hit when its flag is zero. The
terms containing the new flag correct the value when the flag is one. -/
theorem on_flags (I : Finset ℕ) (P : ℕ → ℚ) :
    ∃ c : Finset ℕ → ℚ, ∀ x,
      P (hits I x) = ∑ T ∈ I.powerset, c T * monomial T x := by
  induction I using Finset.induction_on generalizing P with
  | empty => exact ⟨fun _ => P 0, by simp [hits, monomial]⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha⟩ := ih (fun t => P (t + 1))
    obtain ⟨b, hb⟩ := ih (fun t => P t - P (t + 1))
    let c (T : Finset ℕ) := if i ∈ T then b (T.erase i) else a T
    refine ⟨c, ?_⟩
    intro x
    calc
      P (hits (insert i I) x) =
          P (hits I x + 1) + (P (hits I x) - P (hits I x + 1)) * flag i x := by
        by_cases hx : x i = 0
        · simp [hits, filter_insert, hx, flag, hi]
        · simp [hits, filter_insert, hx, flag]
      _ = _ := by
        rw [hb x, ha x, sum_mul, sum_powerset_insert hi, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_congr rfl fun T hT => ?_
        have h : i ∉ T := notMem_mono (mem_powerset.mp hT) hi
        simp [c, h, monomial, mul_comm, mul_left_comm]

#print axioms expansion
#print axioms on_flags

end GridBlock
