import PairProjection

/-!
# Explicit laws on matched pairs

The type Option α models the identity (none) together with the nonzero
classes (some t, t : α). A query on this coordinate is required to be
nonzero. Both states in a pair use the same bit but independent draws.
-/

namespace Zhou

open Finset

variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  [DecidableEq α] [DecidableEq β]

noncomputable def matchAt (t : α) (x : Option α) : ℝ := if x = some t then 1 else 0

def nonzero : Option α → Bool := Option.isSome

namespace Law

/-- Spread probability p uniformly over all nonzero classes. -/
noncomputable def mixture (α : Type) [Fintype α] [Nonempty α]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law (Option α) where
  mass x := if x.isSome then p / Fintype.card α else 1-p
  nonneg x := by split <;> [positivity; linarith]
  total := by
    rw [Fintype.sum_option]
    have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      if_neg, if_true, not_false_eq_true, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem avg_match (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : α) :
    (mixture α p hp hp').avg (matchAt t) = p / Fintype.card α := by
  simp [avg, matchAt, mixture, mul_ite]

noncomputable def selected (α : Type) [Fintype α] [Nonempty α] (b : Bool) :
    Law (Option α) :=
  mixture α (if b then 1 else 0) (by split <;> norm_num) (by split <;> norm_num)

omit [DecidableEq α] in
theorem selected_bit (b : Bool) (x : Option α) (h : 0 < (selected α b).mass x) :
    nonzero x = b := by
  cases b <;> cases x <;> simp_all [nonzero, selected, mixture]

noncomputable def partner (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (h : Fintype.card β ≤ Fintype.card α) (b : Bool) : Law (Option β) := by
  have h' : (Fintype.card β : ℝ) ≤ Fintype.card α := by exact_mod_cast h
  have hle : (Fintype.card β : ℝ) / Fintype.card α ≤ 1 :=
    (div_le_one (by positivity)).mpr h'
  have h0 : (0:ℝ) ≤ (Fintype.card β : ℝ) / Fintype.card α := by positivity
  exact mixture β (1 - if b then (Fintype.card β : ℝ) / Fintype.card α else 0)
    (by split <;> linarith) (by split <;> linarith)

noncomputable def pair (h : Fintype.card β ≤ Fintype.card α) (b : Bool) :
    Law (Option α × Option β) :=
  (selected α b).prod (partner α β h b)

omit [DecidableEq α] [DecidableEq β] in
theorem pair_bit (h : Fintype.card β ≤ Fintype.card α) (b : Bool)
    (x : Option α × Option β) (hx : 0 < (pair h b).mass x) : nonzero x.1 = b := by
  apply selected_bit
  by_contra! he
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg he
    ((partner α β h b).nonneg x.2))) hx

theorem pair_mean (h : Fintype.card β ≤ Fintype.card α) (b : Bool)
    (s : α) (t : β) :
    (pair h b).avg (fun x => matchAt s x.1 + matchAt t x.2) =
      1 / (Fintype.card β : ℝ) := by
  unfold pair
  rw [avg_prod]
  simp only [avg_add, avg_const]
  unfold selected partner
  rw [avg_match, avg_match]
  have ha : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hb : (Fintype.card β : ℝ) ≠ 0 := by positivity
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> field_simp <;> ring

end Law

#print axioms Law.pair_mean
#print axioms Law.pair_bit

end Zhou
