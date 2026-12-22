import DecisionTree
import IntegerEntropy

/-!
The finite entropy estimate for actual adaptive trees. At each leaf at most
D targets remain, and K is any positive upper bound on the expected depth.
The elementary bound uses 144 (variance + 1). GaussianEntropy.lean proves
the sharper bound with 2πe (variance + 1/12) by the same transfer result.
-/

noncomputable section
namespace Zhou.Adaptive
open Finset Real
open scoped Classical

/-- Allow unused weight K - sum p at a dummy observation of size a ≥ 1. -/
private theorem weighted_log_slack {A : Type} (s : Finset A) (p x : A → ℝ) (K a t : ℝ)
    (ht : 0 < t) (ha : 1 ≤ a) (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 < x i)
    (hk : (∑ i ∈ s, p i) ≤ K)
    (h : (∑ i ∈ s, p i * x i) + (K-∑ i ∈ s, p i) * a ≤ K*t) :
    (∑ i ∈ s, p i * log (x i)) ≤ K * log t := by
  have support (u b : ℝ) (hu : 0 ≤ u) (hb : 0 < b) :
      u * log b ≤ u * log t + (u * b - u * t) * t⁻¹ := by
    have h1 := log_le_sub_one_of_pos (div_pos hb ht)
    rw [log_div hb.ne' ht.ne', div_eq_mul_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu
    rw [sub_mul, show u * t * t⁻¹ = u by rw [mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]]
    linarith
  have hs := sum_le_sum (s:=s) (fun i hi => support (p i) (x i) (hp i hi) (hx i hi))
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib] at hs
  have hl := (mul_nonneg (sub_nonneg.mpr hk) (Real.log_nonneg ha)).trans
    (support _ a (sub_nonneg.mpr hk) (lt_of_lt_of_le zero_lt_one ha))
  have hh := mul_le_mul_of_nonneg_right h (inv_pos.mpr ht).le
  linarith only [hh,hl,hs]

namespace Tree
variable {V I : Type} [Fintype V] [Fintype I] {G : I → Type} [∀ i, Fintype (G i)]
variable (T : Tree V G)

def visits (v : V) : ℝ := if T.children v = ∅ then 0 else T.mass v

theorem visits_nonneg (v : V) : 0 ≤ T.visits v := by
  unfold visits
  split
  · exact le_rfl
  · exact (T.mass_pos v).le

theorem cost_eq : T.cost = ∑ v, T.visits v := by
  have h := T.flow.telescope (fun v => (T.depth v : ℝ))
  rw [T.start_sum, T.initial, Nat.cast_zero, sub_zero] at h
  refine Eq.trans h.symm ?_
  apply sum_congr rfl
  intro v _
  rw [T.edge_sum]
  rcases (T.children v).eq_empty_or_nonempty with he|he
  · simp [visits, he]
  · rw [visits, if_neg he.ne_empty, ← T.sum_mass v he]
    apply sum_congr rfl
    intro w hw
    simp [T.step v w hw]

def entropy (v : V) : ℝ :=
  -(∑ w ∈ T.children v, T.probability v w * log (T.probability v w))

theorem leaf_entropy :
    (∑ v, T.visits v * T.entropy v) =
      ∑ v, T.flow.stop v * (-log (T.mass v)) := by
  have h := T.flow.telescope (fun v => -log (T.mass v))
  rw [T.start_sum, T.root_mass, log_one, neg_zero, sub_zero] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro v _
  rw [T.edge_sum]
  rcases (T.children v).eq_empty_or_nonempty with he|he
  · simp [visits, he]
  rw [visits, if_neg he.ne_empty, entropy, mul_neg, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro w _
  rw [← mul_assoc, T.prob_mass,probability,log_div (T.mass_pos w).ne' (T.mass_pos v).ne']
  ring

theorem information (D : ℝ) (hD : 0 < D)
    (hleaf : ∀ v, T.children v = ∅ → T.count v ≤ D) :
    log (T.count T.root / D) ≤ ∑ v, T.visits v * T.entropy v := by
  rw [T.leaf_entropy]
  have he : (∑ v, T.flow.stop v * log (T.count T.root / D)) = log (T.count T.root / D) := by
    rw [← sum_mul, T.flow.stop_one, one_mul]
  refine he.symm.trans_le (sum_le_sum ?_)
  intro v _
  rcases (T.children v).eq_empty_or_nonempty with hv|hv
  · apply mul_le_mul_of_nonneg_left _ (T.flow.stop_nonneg v)
    have h := Real.log_le_log (T.count_pos v) (hleaf v hv)
    rw [mass, ← div_eq_mul_inv, log_div (T.count_pos v).ne' (T.count_pos _).ne',
      log_div (T.count_pos _).ne' hD.ne']
    linarith
  · simp [flow, hv.ne_empty]

theorem total_variance :
    (∑ v, T.visits v * T.variance v) = ∑ v, T.mass v * T.variance v := by
  apply sum_congr rfl
  intro v _
  rcases (T.children v).eq_empty_or_nonempty with h|h
  · simp [variance,h]
  · rw [visits, if_neg h.ne_empty]

/-- Transfer any one-response entropy inequality to a bound for the
whole procedure. For the Gaussian estimate use C = 2 π e and a = 1/12. -/
theorem transfer (B D K C a : ℝ) (hB : 0 ≤ B) (hD : 0 < D) (hK : 0 < K)
    (hC : 0 < C) (ha : 1 ≤ C*a)
    (hb : ∀ v, (T.children v).Nonempty → ∀ c ∈ T.node v, (response (T.query v) c : ℝ) ≤ B)
    (hleaf : ∀ v, T.children v = ∅ → T.count v ≤ D) (hk : T.cost ≤ K)
    (hint : ∀ (s : Finset V) (p : V → ℝ) (y : V → ℕ) (μ : ℝ),
      (∀ i ∈ s, 0 ≤ p i) → (∑ i ∈ s, p i) = 1 → Set.InjOn y s →
      -(∑ i ∈ s, p i * log (p i)) ≤
        log (C * ((∑ i ∈ s, p i * ((y i:ℝ)-μ)^2) + a)) / 2) :
    log (T.count T.root / D) ≤ K/2 *
      log (C * (min (2*B * ∑ i, log (Fintype.card (G i))) ((Fintype.card I : ℝ)^2) / K + a)) := by
  let M := min (2*B * ∑ i, log (Fintype.card (G i))) ((Fintype.card I : ℝ)^2)
  have hv : (∑ v, T.visits v * T.variance v) ≤ M :=
    T.total_variance.trans_le (T.variance_bound B hB hb)
  have hM : 0 ≤ M := le_trans (sum_nonneg (fun v _ =>
    mul_nonneg (T.visits_nonneg v) (T.variance_nonneg v))) hv
  have ha' : 0 < a := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one ha) hC.le
  let t := C * (M/K+a)
  let x (v : V) := C * (T.variance v+a)
  have ht : 0 < t := mul_pos hC (add_pos_of_nonneg_of_pos (div_nonneg hM hK.le) ha')
  have hx (v : V) : 0 < x v :=
    mul_pos hC (add_pos_of_nonneg_of_pos (T.variance_nonneg v) ha')
  rw [T.cost_eq] at hk
  have bound : (∑ v, T.visits v * x v) + (K-∑ v, T.visits v)*(C*a) ≤ K*t := by
    have e : (∑ v, T.visits v * x v) =
        C * (∑ v, T.visits v * T.variance v) + (∑ v, T.visits v)*(C*a) := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      unfold x
      ring
    have et : K*t = C*M+K*(C*a) := by unfold t; field_simp
    rw [e,et]
    linarith only [mul_le_mul_of_nonneg_left hv hC.le]
  have hl := weighted_log_slack univ T.visits x K (C*a) t ht ha (fun v _ => T.visits_nonneg v)
    (fun v _ => hx v) hk bound
  have hnode : (∑ v, T.visits v * T.entropy v) ≤ (∑ v, T.visits v * log (x v)) * (1/2) := by
    rw [sum_mul]
    apply sum_le_sum
    intro v _
    rcases (T.children v).eq_empty_or_nonempty with he|he
    · simp [visits,he]
    rw [mul_assoc, ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hint (T.children v) (T.probability v) (T.answer v) (T.mean v)
      (fun w _ => (T.prob_pos v w).le) (T.prob_one v he) (T.distinct v)) (T.visits_nonneg v)
  change _ ≤ K / 2 * log t
  linarith only [T.information D hD hleaf, hnode, hl]

/-- An unconditional finite decision-tree bound with an elementary proof.
Here D bounds the number of targets remaining at a leaf, and K bounds
the mean number of queries, including variable stopping times. -/
theorem adaptive (B D K : ℝ) (hB : 0 ≤ B) (hD : 0 < D) (hK : 0 < K)
    (hb : ∀ v, (T.children v).Nonempty → ∀ c ∈ T.node v, (response (T.query v) c : ℝ) ≤ B)
    (hleaf : ∀ v, T.children v = ∅ → T.count v ≤ D) (hk : T.cost ≤ K) :
    log (T.count T.root / D) ≤ K/2 *
      log (144 * (min (2*B * ∑ i, log (Fintype.card (G i))) ((Fintype.card I : ℝ)^2) / K + 1)) :=
  T.transfer B D K 144 1 hB hD hK (by norm_num) (by norm_num) hb hleaf hk IntegerEntropy.bound

end Tree
#print axioms Tree.cost_eq
#print axioms Tree.leaf_entropy
#print axioms Tree.information
#print axioms Tree.transfer
#print axioms Tree.adaptive
end Zhou.Adaptive
