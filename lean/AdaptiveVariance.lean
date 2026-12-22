import EntropySum

/-!
The two total variance bounds in the entropy lemma of the recovery paper.
At edge (v,w) the conditional laws at w predict the exact response to the
query at v. The laws at v give the mean response before this query.
-/
noncomputable section
namespace Zhou.Adaptive
open Finset Real

variable {V I : Type} [Fintype V] [Fintype I] {G : I → Type} [∀ i, Fintype (G i)]

structure Marginals (D : Flow V) (G : I → Type) [∀ i, Fintype (G i)] where
  p : V → (i : I) → G i → ℝ
  nonneg : ∀ v i a, 0 ≤ p v i a
  mass : ∀ v i, ∑ a, p v i a = 1
  mean : ∀ v i a, ∑ w, D.edge v w * (p w i a - p v i a) = 0

namespace Marginals

variable {D : Flow V} (P : Marginals D G) (x : V → (i : I) → G i)

omit [Fintype I] in
theorem support {v w : V} (hw : 0 < D.edge v w) (i : I) (a : G i)
    (h : P.p v i a = 0) : P.p w i a = 0 := by
  have hm := P.mean v i a
  simp only [h, sub_zero] at hm
  have hl : D.edge v w * P.p w i a ≤ ∑ y, D.edge v y * P.p y i a :=
    single_le_sum (fun y _ => mul_nonneg (D.edge_nonneg v y) (P.nonneg y i a)) (mem_univ w)
  rw [hm] at hl
  exact le_antisymm (nonpos_of_mul_nonpos_right hl hw) (P.nonneg _ _ _)

/-- Expected match count for the query at v under the law at w. -/
def matchesAt (v w : V) : ℝ := ∑ i, P.p w i (x v i)

def totalVariance : ℝ :=
  ∑ v, ∑ w, D.edge v w * (P.matchesAt x v w - P.matchesAt x v v)^2

private theorem transfer (C : ℝ) (hC : 0 ≤ C) (F g : ℝ → ℝ) (lo hi : I → ℝ)
    (hf : ∀ i v, lo i ≤ ∑ a, F (P.p v i a) ∧ (∑ a, F (P.p v i a)) ≤ hi i)
    (he : ∀ v w, 0 < D.edge v w →
      (P.matchesAt x v w - P.matchesAt x v v)^2 ≤ C *
        ∑ i, ∑ a, (F (P.p w i a) - F (P.p v i a) - g (P.p v i a)*(P.p w i a-P.p v i a))) :
    P.totalVariance x ≤ C * ∑ i, (hi i-lo i) := by
  let L (i : I) (v w : V) :=
    ∑ a, (F (P.p w i a) - F (P.p v i a) - g (P.p v i a)*(P.p w i a-P.p v i a))
  have hb (i : I) : (∑ v, ∑ w, D.edge v w * L i v w) ≤ hi i - lo i :=
    D.potential (fun v => P.p v i) F g (lo i) (hi i)
      (fun v a => P.mean v i a) (hf i)
  calc
    _ ≤ ∑ v, ∑ w, C * ∑ i, D.edge v w * L i v w := by
      apply sum_le_sum
      intro v _
      apply sum_le_sum
      intro w _
      rw [← mul_sum, mul_left_comm C]
      rcases lt_or_eq_of_le (D.edge_nonneg v w) with hw|hw
      · exact mul_le_mul_of_nonneg_left (he v w hw) hw.le
      · simp [← hw]
    _ = C * ∑ i, ∑ v, ∑ w, D.edge v w * L i v w := by
      simp_rw [← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm (f:=fun i v => ∑ w, D.edge v w * L i v w)]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) hC

private theorem entropy_edge (B : ℝ) (hB : 0 ≤ B) (v w : V) (hw : 0 < D.edge v w)
    (hy : P.matchesAt x v w ≤ B) (hm : P.matchesAt x v v ≤ B) :
    (P.matchesAt x v w - P.matchesAt x v v)^2 ≤ 2*B *
      ∑ i, ∑ a, (entropyTerm (P.p w i a) - entropyTerm (P.p v i a) -
        (1 + log (P.p v i a))*(P.p w i a-P.p v i a)) := by
  have he := change_of_sum (fun i => P.p w i (x v i)) (fun i => P.p v i (x v i))
    (fun i => P.nonneg w i (x v i)) (fun i => P.nonneg v i (x v i))
    (fun i => P.support hw i (x v i)) hy hm
  refine he.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro i _
  exact single_le_sum (fun a _ =>
    divergence_nonneg (P.nonneg w i a) (P.nonneg v i a) (P.support hw i a)) (mem_univ (x v i))

/-- The 2 B times sum of log alphabet sizes bound. Only the means on the
support of the current query and the conditional laws need to be bounded. -/
theorem entropy_bound (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ v w, 0 < D.edge v w → P.matchesAt x v w ≤ B ∧ P.matchesAt x v v ≤ B) :
    P.totalVariance x ≤ 2*B * ∑ i, log (Fintype.card (G i)) := by
  have h := P.transfer x (2*B) (by positivity) entropyTerm (fun y => 1+log y)
    (fun i => -log (Fintype.card (G i))) (fun _ => 0)
    (fun i v => entropy_range (P.p v i) (P.nonneg v i) (P.mass v i))
    (fun v w hw => P.entropy_edge x B hB v w hw (hs _ _ hw).1 (hs _ _ hw).2)
  simpa using h

theorem quadratic_bound :
    P.totalVariance x ≤ (Fintype.card I : ℝ)^2 := by
  have h := P.transfer x (Fintype.card I : ℝ) (by positivity) (fun y => y^2)
    (fun y => 2*y) (fun _ => 0) (fun _ => 1)
    (fun i v => square_range (P.p v i) (P.nonneg v i) (P.mass v i)) (by
      intro v w _
      rw [matchesAt, matchesAt, ← sum_sub_distrib]
      have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ))
        (fun i => P.p w i (x v i)-P.p v i (x v i))
      simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
      apply hc.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ a, (P.p w i a - P.p v i a)^2 :=
          single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (x v i))
        _ = _ := by
          apply sum_congr rfl
          intro a _
          ring)
  simpa [sq] using h

theorem variance_bound (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ v w, 0 < D.edge v w → P.matchesAt x v w ≤ B ∧ P.matchesAt x v v ≤ B) :
    P.totalVariance x ≤ min (2*B * ∑ i, log (Fintype.card (G i))) ((Fintype.card I : ℝ)^2) :=
  le_min (P.entropy_bound x B hB hs) (P.quadratic_bound x)

end Marginals
#print axioms Marginals.support
#print axioms Marginals.entropy_bound
#print axioms Marginals.quadratic_bound
#print axioms Marginals.variance_bound
end Zhou.Adaptive
