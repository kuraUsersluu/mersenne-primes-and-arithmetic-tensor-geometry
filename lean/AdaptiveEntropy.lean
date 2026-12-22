import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Finite decision trees in the recovery paper. The mass of an edge is the
probability of visiting its child. The assumptions are local conservation
of mass and the conditional mean identities of the coordinate laws.
The objective is the total conditional variance of responses along a path.
The proof allows several parents at a node. No independence between
coordinates of the input distribution is assumed.
-/

noncomputable section
namespace Zhou.Adaptive
open Finset Real

/-- Scalar form of the entropy inequality, including vanishing masses.
The support condition excludes positive child mass at a parent null event. -/
theorem entropy_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    (√x - √y)^2 ≤ x * log x - y * log y - (1 + log y)*(x-y) := by
  by_cases hz : x = 0
  · rw [hz, Real.sqrt_zero]
    nlinarith only [Real.sq_sqrt hy]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hy' : 0 < y := lt_of_le_of_ne hy (fun h => hz (hs h.symm))
  have hsx := Real.sqrt_pos.mpr hx'
  have hsy := Real.sqrt_pos.mpr hy'
  have h := Real.log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [Real.log_div hsy.ne' hsx.ne', Real.log_sqrt hy, Real.log_sqrt hx] at h
  have hq : x*(√y / √x) = √x * √y := by
    field_simp
    exact (Real.sq_sqrt hx).symm
  have hh := mul_le_mul_of_nonneg_left h hx
  rw [mul_sub x (√y / √x), hq] at hh
  nlinarith only [hh, Real.sq_sqrt hx, Real.sq_sqrt hy]

variable {A : Type} [Fintype A]

def entropyTerm (x : ℝ) := x * log x

theorem entropy_range (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    -log (Fintype.card A) ≤ ∑ a, entropyTerm (p a) ∧
      (∑ a, entropyTerm (p a)) ≤ 0 := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by
    intro he
    have h0 : Fintype.card A = 0 := by exact_mod_cast he
    haveI := Fintype.card_eq_zero_iff.mp h0
    simp at hs
  have hn' : 0 < (Fintype.card A : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hn)
  constructor
  · let u : ℝ := (Fintype.card A : ℝ)⁻¹
    have hu : 0 < u := inv_pos.mpr hn'
    have hmass : ∑ _a : A, u = 1 := by simp [u, hn]
    have h : ∑ a : A, (u * log u + (1 + log u)*(p a-u)) ≤
        ∑ a, entropyTerm (p a) := by
      apply sum_le_sum
      intro a _
      unfold entropyTerm
      have ht := entropy_gap (p a) u (hp a) hu.le (fun he => (hu.ne' he).elim)
      linarith [sq_nonneg (√(p a) - √u)]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, hs, hmass] at h
    simpa [u] using h
  · apply sum_nonpos
    intro a ha
    have hm : p a ≤ 1 := (single_le_sum (fun i _ => hp i) ha).trans hs.le
    exact mul_nonpos_of_nonneg_of_nonpos (hp a) (Real.log_nonpos (hp a) hm)

theorem square_range (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    0 ≤ (∑ a, (p a)^2) ∧ (∑ a, (p a)^2) ≤ 1 := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ a, p a := by
      apply sum_le_sum
      intro a ha
      have hm : p a ≤ 1 := (single_le_sum (fun i _ => hp i) ha).trans hs.le
      nlinarith [hp a]
    _ = 1 := hs

variable {V I : Type} [Fintype V] [Fintype I]

/-- Arriving mass plus initial mass equals departing mass plus terminal mass.
For a decision tree, start is concentrated at the root and stop at the leaves. -/
structure Flow (V : Type) [Fintype V] where
  start : V → ℝ
  stop : V → ℝ
  edge : V → V → ℝ
  start_nonneg : ∀ i, 0 ≤ start i
  stop_nonneg : ∀ i, 0 ≤ stop i
  edge_nonneg : ∀ i j, 0 ≤ edge i j
  start_one : ∑ i, start i = 1
  balance : ∀ i, start i + (∑ j, edge j i) = stop i + ∑ j, edge i j

namespace Flow
variable (D : Flow V)

theorem stop_one : ∑ i, D.stop i = 1 := by
  have h := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => D.balance i)
  rw [sum_add_distrib, sum_add_distrib, D.start_one, sum_comm (f:=fun i j => D.edge j i)] at h
  linarith

theorem telescope (f : V → ℝ) :
    (∑ v, ∑ w, D.edge v w * (f w - f v)) =
      (∑ v, D.stop v * f v) - ∑ v, D.start v * f v := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [sum_comm (f:=fun v w => D.edge v w * f w)]
  simp_rw [← sum_mul]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := congrArg (fun x => x * f i) (D.balance i)
  dsimp at h
  linarith only [show D.start i * f i + (∑ j, D.edge j i) * f i =
      D.stop i * f i + (∑ j, D.edge i j) * f i by simpa only [add_mul] using h]

/-- Use a convex potential F and its supporting slopes g. -/
theorem potential (p : V → A → ℝ) (F g : ℝ → ℝ) (lo hi : ℝ)
    (hm : ∀ v a, ∑ w, D.edge v w * (p w a - p v a) = 0)
    (hf : ∀ v, lo ≤ ∑ a, F (p v a) ∧ (∑ a, F (p v a)) ≤ hi) :
    (∑ v, ∑ w, D.edge v w *
      ∑ a, (F (p w a) - F (p v a) - g (p v a) * (p w a - p v a))) ≤ hi-lo := by
  have zero (v : V) :
      ∑ w, D.edge v w * ∑ a, g (p v a) * (p w a - p v a) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    simp_rw [mul_left_comm (D.edge v _) (g (p v a)), ← mul_sum, hm, mul_zero]
  have step (v : V) :
      (∑ w, D.edge v w *
        ∑ a, (F (p w a) - F (p v a) - g (p v a) * (p w a - p v a))) =
      ∑ w, D.edge v w * ((∑ a, F (p w a)) - ∑ a, F (p v a)) := by
    simp_rw [sum_sub_distrib, mul_sub (D.edge v _)]
    rw [sum_sub_distrib, zero, sub_zero]
  simp_rw [step]
  rw [D.telescope (fun v => ∑ a, F (p v a))]
  have hu : (∑ v, D.stop v * ∑ a, F (p v a)) ≤ ∑ v, D.stop v * hi :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (D.stop_nonneg i))
  have hl : (∑ v, D.start v * lo) ≤ ∑ v, D.start v * ∑ a, F (p v a) :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (D.start_nonneg i))
  rw [← sum_mul, D.stop_one, one_mul] at hu
  rw [← sum_mul, D.start_one, one_mul] at hl
  exact sub_le_sub hu hl

end Flow

#print axioms entropy_gap
#print axioms entropy_range
#print axioms square_range
#print axioms Flow.stop_one
#print axioms Flow.telescope
#print axioms Flow.potential
end Zhou.Adaptive
