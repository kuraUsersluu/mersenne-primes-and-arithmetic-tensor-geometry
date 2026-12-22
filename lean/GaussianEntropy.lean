import TreeEntropy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Entropy of integer responses and adaptive recovery

For a real center μ, translate the integer observations by −μ and put
the mass at each point on a half-open interval of length one around it.
The intervals are disjoint. Integrating the entropy inequality over each
one gives the variance correction 1/12, including for atoms of mass zero.
-/

noncomputable section
namespace Zhou.Adaptive
open Finset Real MeasureTheory
open scoped Real

namespace GaussianEntropy
variable {A : Type}

private theorem unit_moment (c : ℝ) :
    (∫ x in c-1/2..c+1/2, x^2) = c^2 + 1/12 := by
  rw [integral_pow]
  norm_num
  ring

/-- Integrate the comparison with exp(−b x²) / z on one cell. -/
private theorem cell (p c b z : ℝ) (hp : 0 ≤ p) (hz : 0 < z) :
    -(p * log p) ≤
      (∫ x in Set.Ioc (c-1/2) (c+1/2), exp (-b * x^2)) / z +
        p * (log z - 1 + b/12) + b * (p * c^2) := by
  have hpoint (x : ℝ) :
      p * (1 - log p - log z) - p*b*x^2 ≤ exp (-b * x^2) / z := by
    have hx := div_pos (exp_pos (-b * x^2)) hz
    have h := (sq_nonneg _).trans (entropy_gap p _ hp hx.le (fun he => (hx.ne' he).elim))
    rw [log_div (exp_pos _).ne' hz.ne', log_exp] at h
    linarith only [h]
  have hl : c - 1/2 ≤ c + 1/2 := by linarith
  have he :
      (∫ x in c-1/2..c+1/2, p * (1 - log p - log z) - p*b*x^2) ≤
        ∫ x in c-1/2..c+1/2, exp (-b * x^2) / z := by
    apply intervalIntegral.integral_mono hl
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact hpoint
  rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      unit_moment, intervalIntegral.integral_div, intervalIntegral.integral_of_le hl] at he
  linarith only [he]

/-- A shared endpoint belongs to just one of the two adjacent cells.
The Gaussian integral on the whole line bounds their total mass. -/
theorem sum_cells (s : Finset A) (y : A → ℝ) {b : ℝ} (hb : 0 < b)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i + 1 ≤ y j ∨ y j + 1 ≤ y i) :
    (∑ i ∈ s, ∫ x in Set.Ioc (y i-1/2) (y i+1/2), exp (-b * x^2)) ≤ √(π/b) := by
  let I (i : A) := Set.Ioc (y i-1/2) (y i+1/2)
  have hd : Set.Pairwise (↑s : Set A) (fun i j => Disjoint (I i) (I j)) := by
    intro i hi j hj hne
    rcases sep i hi j hj hne with h|h
    · exact Set.Ioc_disjoint_Ioc_of_le (by linarith : y i+1/2 ≤ y j-1/2)
    · exact (Set.Ioc_disjoint_Ioc_of_le (by linarith : y j+1/2 ≤ y i-1/2)).symm
  have hint := integrable_exp_neg_mul_sq hb
  rw [← integral_biUnion_finset s (s := I) (fun _ _ => measurableSet_Ioc) hd
        (fun _ _ => hint.integrableOn)]
  exact (setIntegral_le_integral hint (Filter.Eventually.of_forall
    (fun x => (exp_pos (-b * x^2)).le))).trans_eq (integral_gaussian b)

/-- The estimate holds about any center. The optimal choice is the mean. -/
theorem separated (s : Finset A) (p y : A → ℝ) (μ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i + 1 ≤ y j ∨ y j + 1 ≤ y i) :
    -(∑ i ∈ s, p i * log (p i)) ≤
      log (2 * π * exp 1 * ((∑ i ∈ s, p i * (y i-μ)^2) + 1/12)) / 2 := by
  let v := (∑ i ∈ s, p i * (y i-μ)^2) + 1/12
  have hv : 0 < v :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
      (by norm_num)
  let b := (2*v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let z := √(π/b)
  have hz : 0 < z := sqrt_pos.mpr (div_pos pi_pos hb)
  have hh := sum_le_sum (s := s) (fun i hi => cell (p i) (y i-μ) b z (hp i hi) hz)
  simp only [sum_neg_distrib, sum_add_distrib, ← Finset.sum_div, ← sum_mul, ← mul_sum,
    hs, one_mul] at hh
  have hm : (∑ i ∈ s, ∫ x in Set.Ioc (y i-μ-1/2) (y i-μ+1/2), exp (-b * x^2)) / z ≤ 1 := by
    apply (div_le_one hz).mpr
    apply sum_cells s (fun i => y i - μ) hb
    intro i hi j hj hne
    rcases sep i hi j hj hne with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hvb : b * ((∑ i ∈ s, p i * (y i-μ)^2) + 1/12) = 1/2 := by
    change b*v = 1/2
    unfold b
    field_simp
  have hl : log z + 1/2 = log (2 * π * exp 1 * v) / 2 := by
    have h : 2 * π * exp 1 * v = π/b * exp 1 := by
      unfold b
      rw [div_inv_eq_mul]
      ring
    unfold z
    rw [log_sqrt (div_pos pi_pos hb).le, h, log_mul (div_pos pi_pos hb).ne'
      (exp_pos 1).ne', log_exp]
    ring
  change _ ≤ log (2 * π * exp 1 * v) / 2
  linarith only [hh,hm,hvb,hl]

theorem integer_bound (s : Finset A) (p : A → ℝ) (y : A → ℤ) (μ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) (hinj : Set.InjOn y s) :
    -(∑ i ∈ s, p i * log (p i)) ≤
      log (2 * π * exp 1 * ((∑ i ∈ s, p i * ((y i:ℝ)-μ)^2) + 1/12)) / 2 := by
  refine separated s p (fun i => (y i : ℝ)) μ hp hs ?_
  intro i hi j hj hne
  have hn : y i ≠ y j := fun h => hne (hinj hi hj h)
  have h : y i + 1 ≤ y j ∨ y j + 1 ≤ y i := by omega
  change (y i : ℝ) + 1 ≤ y j ∨ (y j : ℝ) + 1 ≤ y i
  exact h.imp (fun hi => by exact_mod_cast hi) (fun hj => by exact_mod_cast hj)

theorem bound (s : Finset A) (p : A → ℝ) (y : A → ℕ) (μ : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) (hinj : Set.InjOn y s) :
    -(∑ i ∈ s, p i * log (p i)) ≤
      log (2 * π * exp 1 * ((∑ i ∈ s, p i * ((y i:ℝ)-μ)^2) + 1/12)) / 2 := by
  have h : Set.InjOn (fun i => (y i : ℤ)) s :=
    fun _ hi _ hj e => hinj hi hj (Int.ofNat_inj.mp e)
  simpa only [Int.cast_natCast] using integer_bound s p _ μ hp hs h

private theorem slack : 1 ≤ 2 * π * exp 1 * (1/12) := by
  have h := bound ({0} : Finset ℕ) (fun _ => 1) id 0
    (fun _ _ => zero_le_one) (by simp) (Set.injOn_id _)
  apply (log_nonneg_iff (by positivity : 0 < 2 * π * exp 1 * (1/12))).mp
  simp only [sum_singleton, log_one, mul_zero, neg_zero, id_eq, Nat.cast_zero,
    sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  linarith only [h]

end GaussianEntropy

namespace Tree
variable {V I : Type} [Fintype V] [Fintype I] {G : I → Type} [∀ i, Fintype (G i)]

/-- Zero mean depth forces the root to be a leaf. -/
theorem zero_cost (T : Tree V G) (D : ℝ)
    (hleaf : ∀ v, T.children v = ∅ → T.count v ≤ D) (hk : T.cost = 0) :
    T.count T.root ≤ D := by
  apply hleaf
  by_contra h
  have he : T.visits T.root ≤ ∑ v, T.visits v :=
    single_le_sum (fun v _ => T.visits_nonneg v) (mem_univ T.root)
  rw [← T.cost_eq, hk, visits, if_neg h, T.root_mass] at he
  exact one_ne_zero (le_antisymm he zero_le_one)

/-- The finite tree bound with the Gaussian entropy constant. B bounds
responses on the realized paths, D the number of targets at a leaf and
K the mean depth from above. -/
theorem adaptive_gaussian (T : Tree V G) (B D K : ℝ)
    (hB : 0 ≤ B) (hD : 0 < D) (hK : 0 < K)
    (hb : ∀ v, (T.children v).Nonempty → ∀ c ∈ T.node v, (response (T.query v) c : ℝ) ≤ B)
    (hleaf : ∀ v, T.children v = ∅ → T.count v ≤ D) (hk : T.cost ≤ K) :
    log (T.count T.root / D) ≤ K/2 *
      log (2 * π * exp 1 *
        (min (2*B * ∑ i, log (Fintype.card (G i))) ((Fintype.card I : ℝ)^2) / K + 1/12)) :=
  T.transfer B D K (2 * π * exp 1) (1/12) hB hD hK (by positivity)
    GaussianEntropy.slack hb hleaf hk GaussianEntropy.bound

end Tree

#print axioms GaussianEntropy.sum_cells
#print axioms GaussianEntropy.separated
#print axioms GaussianEntropy.integer_bound
#print axioms GaussianEntropy.bound
#print axioms Tree.zero_cost
#print axioms Tree.adaptive_gaussian

end Zhou.Adaptive
