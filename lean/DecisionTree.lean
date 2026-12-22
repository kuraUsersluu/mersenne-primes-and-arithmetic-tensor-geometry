import AdaptiveVariance

/-!
Deterministic decision trees for sums of matches. The input law is uniform
on the finite set at the root. Each nonterminal node partitions its targets
by their actual integer responses, with a distinct response for each child.
We discard unused nodes. All probability identities follow from the sets.
-/

noncomputable section
namespace Zhou.Adaptive
open Finset Real
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {G : I → Type} [∀ i, Fintype (G i)]

def response (x c : (i : I) → G i) : ℕ :=
  ∑ i, if c i = x i then 1 else 0

/-- A node records the targets reaching it. Queries may use any of
the symbols, so the bound applies in particular to nonzero queries. -/
structure Tree (V : Type) [Fintype V] (G : I → Type) [∀ i, Fintype (G i)] where
  root : V
  node : V → Finset ((i : I) → G i)
  live : ∀ v, (node v).Nonempty
  children : V → Finset V
  origin : ∀ v, root ∉ children v
  parent : ∀ w, w ≠ root → ∃! v, w ∈ children v
  depth : V → ℕ
  initial : depth root = 0
  step : ∀ v w, w ∈ children v → depth w = depth v + 1
  query : V → (i : I) → G i
  answer : V → V → ℕ
  distinct : ∀ v, Set.InjOn (answer v) (children v)
  correct : ∀ v w, w ∈ children v → ∀ c ∈ node w, answer v w = response (query v) c
  partition : ∀ v, (children v).Nonempty → (children v).biUnion node = node v

namespace Tree
variable (T : Tree V G)

def count (v : V) : ℝ := (T.node v).card
def mass (v : V) : ℝ := T.count v * (T.count T.root)⁻¹

theorem count_pos (v : V) : 0 < T.count v := by
  unfold count
  exact_mod_cast card_pos.mpr (T.live v)

theorem mass_pos (v : V) : 0 < T.mass v :=
  mul_pos (T.count_pos v) (inv_pos.mpr (T.count_pos _))

theorem root_mass : T.mass T.root = 1 := mul_inv_cancel₀ (T.count_pos _).ne'

theorem split (v : V) (hv : (T.children v).Nonempty) (f : ((i : I) → G i) → ℝ) :
    ∑ w ∈ T.children v, ∑ c ∈ T.node w, f c = ∑ c ∈ T.node v, f c := by
  have hd : (↑(T.children v) : Set V).PairwiseDisjoint T.node := by
    intro w hw z hz h
    exact disjoint_left.mpr fun c hc hd =>
      h (T.distinct v hw hz ((T.correct v w hw c hc).trans (T.correct v z hz c hd).symm))
  rw [← sum_biUnion hd, T.partition v hv]

theorem sum_count (v : V) (hv : (T.children v).Nonempty) :
    ∑ w ∈ T.children v, T.count w = T.count v := by
  simpa [count] using T.split v hv (fun _ => 1)

theorem sum_mass (v : V) (hv : (T.children v).Nonempty) :
    ∑ w ∈ T.children v, T.mass w = T.mass v := by
  simp only [mass, ← sum_mul, T.sum_count v hv]

def flow : Flow V where
  start := fun v => if v = T.root then 1 else 0
  stop := fun v => if T.children v = ∅ then T.mass v else 0
  edge := fun v w => if w ∈ T.children v then T.mass w else 0
  start_nonneg := by intro v; split <;> norm_num
  stop_nonneg := by intro v; split; exact (T.mass_pos v).le; exact le_rfl
  edge_nonneg := by intro v w; split; exact (T.mass_pos w).le; exact le_rfl
  start_one := by simp
  balance := by
    intro v
    refine Eq.trans (b := T.mass v) ?_ ?_
    · by_cases hv : v = T.root
      · subst v
        simp [T.origin,T.root_mass]
      · obtain ⟨p,hp,hu⟩ := T.parent v hv
        rw [if_neg hv, zero_add, sum_eq_single p, if_pos hp]
        · exact fun w _ hw => if_neg (fun h => hw (hu w h))
        · simp
    · rw [sum_ite_mem, univ_inter]
      rcases (T.children v).eq_empty_or_nonempty with h|h
      · simp [h]
      · rw [if_neg h.ne_empty, zero_add, T.sum_mass v h]

theorem edge_sum (v : V) (f : V → ℝ) :
    ∑ w, T.flow.edge v w * f w = ∑ w ∈ T.children v, T.mass w * f w := by
  simp only [flow, ite_mul, zero_mul, sum_ite_mem, univ_inter]

theorem start_sum (f : V → ℝ) : ∑ v, T.flow.start v * f v = f T.root := by
  simp [flow]

def frequency (v : V) (i : I) (a : G i) : ℝ :=
  (∑ c ∈ T.node v, if c i = a then (1:ℝ) else 0) * (T.count v)⁻¹

theorem frequency_mean (v : V) (i : I) (a : G i) :
    ∑ w, T.flow.edge v w * (T.frequency w i a - T.frequency v i a) = 0 := by
  rw [T.edge_sum]
  rcases (T.children v).eq_empty_or_nonempty with h|h
  · simp [h]
  have hf (z : V) : T.mass z * T.frequency z i a =
      (∑ c ∈ T.node z, if c i = a then (1:ℝ) else 0) * (T.count T.root)⁻¹ := by
    unfold mass frequency
    have hn := (T.count_pos z).ne'
    field_simp
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, T.sum_mass v h, hf]
  rw [← sum_mul, T.split v h (fun c => if c i = a then 1 else 0), sub_self]

def marginals : Marginals T.flow G where
  p := T.frequency
  nonneg := by
    intro v i a
    exact mul_nonneg (sum_nonneg (fun c _ => by split <;> norm_num)) (inv_nonneg.mpr (T.count_pos _).le)
  mass := by
    intro v i
    unfold frequency
    rw [← sum_mul, sum_comm]
    have h := mul_inv_cancel₀ (T.count_pos v).ne'
    simpa [count] using h
  mean := T.frequency_mean

theorem mean_response (v w : V) :
    T.marginals.matchesAt T.query v w =
      (∑ c ∈ T.node w, (response (T.query v) c : ℝ)) * (T.count w)⁻¹ := by
  simp only [Marginals.matchesAt, marginals, frequency, ← sum_mul]
  rw [sum_comm]
  simp [response]

theorem child_response {v w : V} (hw : w ∈ T.children v) :
    T.marginals.matchesAt T.query v w = (T.answer v w : ℝ) := by
  rw [T.mean_response]
  have h : ∑ c ∈ T.node w, (response (T.query v) c : ℝ) = T.count w * T.answer v w := by
    calc
      _ = ∑ _c ∈ T.node w, (T.answer v w : ℝ) := sum_congr rfl
        (fun c hc => by rw [T.correct v w hw c hc])
      _ = _ := by simp [count]
  rw [h, mul_right_comm, mul_inv_cancel₀ (T.count_pos w).ne', one_mul]

def mean (v : V) : ℝ := T.marginals.matchesAt T.query v v

def probability (v w : V) : ℝ := T.mass w / T.mass v

theorem prob_pos (v w : V) : 0 < T.probability v w := div_pos (T.mass_pos w) (T.mass_pos v)

theorem prob_one (v : V) (h : (T.children v).Nonempty) :
    ∑ w ∈ T.children v, T.probability v w = 1 := by
  simp only [probability, div_eq_mul_inv, ← sum_mul, T.sum_mass v h, mul_inv_cancel₀ (T.mass_pos v).ne']

theorem prob_mass (v w : V) : T.mass v * T.probability v w = T.mass w :=
  mul_div_cancel₀ _ (T.mass_pos v).ne'

def variance (v : V) : ℝ :=
  ∑ w ∈ T.children v, T.probability v w * ((T.answer v w : ℝ) - T.mean v)^2

theorem variance_nonneg (v : V) : 0 ≤ T.variance v :=
  sum_nonneg (fun w _ => mul_nonneg (T.prob_pos v w).le (sq_nonneg _))

def cost : ℝ := ∑ v, T.flow.stop v * T.depth v

theorem variance_bound (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ v, (T.children v).Nonempty → ∀ c ∈ T.node v, (response (T.query v) c : ℝ) ≤ B) :
    (∑ v, T.mass v * T.variance v) ≤
      min (2*B * ∑ i, log (Fintype.card (G i))) ((Fintype.card I : ℝ)^2) := by
  have hm (v w : V) (hw : w ∈ T.children v) :
      T.marginals.matchesAt T.query v w ≤ B ∧ T.marginals.matchesAt T.query v v ≤ B := by
    have hv : (T.children v).Nonempty := ⟨w,hw⟩
    constructor
    · obtain ⟨c,hc⟩ := T.live w
      have hc' : c ∈ T.node v := by
        rw [← T.partition v hv]
        exact mem_biUnion.mpr ⟨w,hw,hc⟩
      rw [T.child_response hw, T.correct v w hw c hc]
      exact hb v hv c hc'
    · rw [T.mean_response, ← div_eq_mul_inv, div_le_iff₀ (T.count_pos v)]
      calc
        _ ≤ ∑ _c ∈ T.node v, B := sum_le_sum (hb v hv)
        _ = _ := by simp [count, mul_comm]
  have hv := T.marginals.variance_bound T.query B hB (by
    intro v w hw
    by_cases h : w ∈ T.children v
    · exact hm v w h
    · simp [flow,h] at hw)
  refine le_trans (le_of_eq ?_) hv
  apply sum_congr rfl
  intro v _
  rw [T.edge_sum, variance, mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [← mul_assoc, T.prob_mass, T.child_response hw]
  rfl

end Tree
#print axioms Tree.variance_bound
end Zhou.Adaptive
