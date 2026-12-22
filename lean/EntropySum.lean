import AdaptiveEntropy

/-!
# A squared difference of total masses

For nonnegative arrays a and b with the support of a contained in that
of b, summing first can only decrease the relative entropy. If both
totals are at most B, this bounds the squared change of their sum by
2B times the original entropy cost. Neither array needs total mass one.
-/

noncomputable section
namespace Zhou.Adaptive
open Finset Real

/-- The gap between x log x and its tangent at y. We use the value at
y = 0 only when x = 0 as well. -/
def divergence (x y : ℝ) := entropyTerm x - entropyTerm y - (1 + log y) * (x-y)

theorem divergence_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    0 ≤ divergence x y :=
  (sq_nonneg _).trans (entropy_gap x y hx hy hs)

private theorem slope {x y B : ℝ} (hy : 0 < y) (h : y ≤ x) (hc : x ≤ B) :
    x-y ≤ B * (log x - log y) := by
  have hx := hy.trans_le h
  have he := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at he
  have hs := (le_div_iff₀ hx).mp (show log y - log x + 1 ≤ y/x by linarith)
  have hn := Real.log_le_log hy h
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hn)]

/-- Splitting at the midpoint halves the total of the squared lengths.
The two short intervals already give the bound on the cross term. -/
private theorem midpoint (B : ℝ) (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : x ≤ B) (h2 : y ≤ B) :
    ((n:ℝ)+1) * ((x-y)^2 - 2*B*divergence x y) ≤ (x-y)^2 := by
  induction n generalizing x y with
  | zero =>
    have h := divergence_nonneg hx.le hy.le (fun h => (hy.ne' h).elim)
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact sub_le_self _ (mul_nonneg (by linarith) h)
  | succ n ih =>
    let m := (x+y)/2
    have hm : 0 < m := by dsimp [m]; positivity
    have hc : m ≤ B := by dsimp [m]; linarith
    have hxy : (m-y)^2 ≤ B * (log m - log y) * (m-y) := by
      rcases le_total y m with h|h
      · simpa only [sq] using mul_le_mul_of_nonneg_right (slope hy h hc) (sub_nonneg.mpr h)
      · have hh := mul_le_mul_of_nonneg_right (slope hm h h2) (sub_nonneg.mpr h)
        linarith only [hh]
    have hsum : 2*((n:ℝ)+1) * ((x-y)^2 - 2*B*divergence x y) ≤ (x-y)^2 := by
      have ha := ih hx hm h1 hc
      have hb := ih hm hy hc h2
      have he := mul_le_mul_of_nonneg_left hxy (show 0 ≤ (n:ℝ)+1 by positivity)
      unfold divergence entropyTerm at ha hb ⊢
      dsimp only [m] at ha hb he
      linarith only [ha,hb,he]
    rw [Nat.cast_succ]
    rcases le_total ((x-y)^2 - 2*B*divergence x y) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _)
    · linarith only [hsum, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h]

theorem divergence_bound {x y B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0)
    (h1 : x ≤ B) (h2 : y ≤ B) :
    (x-y)^2 ≤ 2*B*divergence x y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    unfold divergence entropyTerm
    linarith only [sq_nonneg y, mul_nonneg (sub_nonneg.mpr h2) hy]
  have hy' := lt_of_le_of_ne hy (fun he => h.ne' (hs he.symm))
  by_contra! he
  have hp := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt ((x-y)^2 / ((x-y)^2 - 2*B*divergence x y))
  linarith only [(div_lt_iff₀ hp).mp hn,midpoint B n h hy' h1 h2,hp]

variable {I : Type} [Fintype I]

theorem divergence_sum (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, b i = 0 → a i = 0) :
    divergence (∑ i, a i) (∑ i, b i) ≤ ∑ i, divergence (a i) (b i) := by
  have small (i : I) : a i ≤ ∑ j, a j :=
    single_le_sum (fun j _ => ha j) (mem_univ i)
  rcases (sum_nonneg (s:=univ) (fun i _ => ha i)).eq_or_lt with h|h
  · have he : ∀ i, a i = 0 := fun i => le_antisymm ((small i).trans h.ge) (ha i)
    have hz (y : ℝ) : divergence 0 y = y := by unfold divergence entropyTerm; ring
    simp [he,hz]
  have h' : 0 < ∑ i, b i := by
    by_contra! hn
    have he (i : I) : a i = 0 :=
      hs i (le_antisymm ((single_le_sum (fun j _ => hb j) (mem_univ i)).trans hn) (hb i))
    simp [he] at h
  let t := (∑ i, a i) / ∑ i, b i
  have ht : 0 < t := div_pos h h'
  have hil (i : I) : a i * log t + b i * (1-t) ≤ divergence (a i) (b i) := by
    rcases (hb i).eq_or_lt with hi|hi
    · have hz := hs i hi.symm
      simp [divergence,entropyTerm,hz,← hi]
    have hpos := mul_pos hi ht
    have hl := divergence_nonneg (ha i) hpos.le (fun he => (hpos.ne' he).elim)
    unfold divergence entropyTerm at hl ⊢
    rw [log_mul hi.ne' ht.ne'] at hl
    linarith only [hl]
  refine le_trans (le_of_eq ?_) (sum_le_sum (fun i _ => hil i))
  have hid : (∑ i, b i) * t = ∑ i, a i := mul_div_cancel₀ _ h'.ne'
  have hlog : log t = log (∑ i, a i) - log (∑ i, b i) := log_div h.ne' h'.ne'
  rw [sum_add_distrib,← sum_mul,← sum_mul,hlog,mul_sub _ 1 t,hid]
  unfold divergence entropyTerm
  ring

theorem change_of_sum (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, b i = 0 → a i = 0) {B : ℝ} (h1 : ∑ i, a i ≤ B) (h2 : ∑ i, b i ≤ B) :
    ((∑ i, a i) - ∑ i, b i)^2 ≤ 2*B * ∑ i, divergence (a i) (b i) := by
  have h0 (h : ∑ i, b i = 0) : ∑ i, a i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact hs i (le_antisymm ((single_le_sum (fun j _ => hb j) hi).trans h.le) (hb i))
  have hB := (sum_nonneg (s:=univ) (fun i _ => hb i)).trans h2
  exact (divergence_bound (sum_nonneg fun i _ => ha i) (sum_nonneg fun i _ => hb i)
    h0 h1 h2).trans (mul_le_mul_of_nonneg_left (divergence_sum a b ha hb hs) (by positivity))

#print axioms divergence_nonneg
#print axioms divergence_bound
#print axioms divergence_sum
#print axioms change_of_sum
end Zhou.Adaptive
