import FiniteInverse

/-!
# Positive exact weights for a finite family of observations

For a finite space Ω, key i records one observation. The family may
contain repetitions with different signs. In the product application
one uses the pairs (S,T), T ⊆ S, |S| ≤ d, with key equal to restriction
to S ∖ T. Only relative bounds on pairs of observations enter the proof.
The same argument over ℚ gives rational weights.
-/

namespace Zhou.Quadrature

open Finset

variable {K : Type} [Field K] {Ω Z J : Type} [Fintype Ω] [DecidableEq Z]
  (key : J → Ω → Z) (μ ν : Ω → K)

def cell (i : J) (z : Z) := univ.filter fun x => key i x = z

/-- Weighted sum in a cell, divided by its reference mass. An empty
cell contributes zero. -/
noncomputable def mean (ρ f : Ω → K) (u : J × Z) :=
  (∑ x ∈ cell key u.1 u.2, ρ x * f x) / (∑ x ∈ cell key u.1 u.2, μ x)

variable [Fintype J] (σ : J → K)

noncomputable def assemble (a : J × Z → K) (x : Ω) :=
  ∑ j, σ j * a (j, key j x)

noncomputable def correction : (J × Z → K) →ₗ[K] (J × Z → K) where
  toFun a := mean key μ (ν - μ) (assemble key σ a)
  map_add' a b := by
    funext u
    simp only [mean, assemble, Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' r a := by
    funext u
    simp only [mean, assemble, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ r, ← mul_sum, mul_div_assoc]

variable [Fintype Z]

theorem adjoint (f w : Ω → K) :
    (∑ x, μ x * f x * assemble key σ (mean key μ (ν-μ) w) x) =
    ∑ x, (ν x - μ x) * w x * assemble key σ (mean key μ μ f) x := by
  simp only [assemble, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset J))]
  apply sum_congr rfl
  intro j _
  rw [← sum_fiberwise univ (key j), ← sum_fiberwise univ (key j)
    (fun x => (ν x - μ x) * w x * (σ j * mean key μ μ f (j, key j x)))]
  apply sum_congr rfl
  intro z _
  have fix (a : J × Z → K) (g : Ω → K) :
      (∑ x ∈ cell key j z, g x * (σ j * a (j, key j x))) =
      (∑ x ∈ cell key j z, g x) * (σ j * a (j,z)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  unfold cell at fix
  rw [fix (mean key μ (ν-μ) w) (fun x => μ x * f x),
      fix (mean key μ μ f) (fun x => (ν x - μ x) * w x)]
  simp only [mean, cell, Pi.sub_apply]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K] {ε : K}

/-- Every pair of cells is measured to relative error at most ε. -/
def pairError (ε : K) : Prop := ∀ i z j t,
  |∑ x ∈ (cell key i z).filter (fun x => key j x = t), (ν x - μ x)| ≤
   ε * ∑ x ∈ (cell key i z).filter (fun x => key j x = t), μ x

omit [Fintype J] in
theorem mean_bound (hμ : ∀ x, 0 ≤ μ x) (hε : 0 ≤ ε) (h : pairError key μ ν ε)
    (j : J) (g : Z → K) {M : K} (hM : 0 ≤ M) (hg : ∀ t, |g t| ≤ M) (u : J × Z) :
    |mean key μ (ν-μ) (fun x => g (key j x)) u| ≤ ε * M := by
  rcases u with ⟨i,z⟩
  simp only [mean, Pi.sub_apply]
  have hm : 0 ≤ ∑ x ∈ cell key i z, μ x := sum_nonneg fun x _ => hμ x
  rcases hm.eq_or_lt with h0 | hp
  · rw [← h0, div_zero, abs_zero]
    exact mul_nonneg hε hM
  rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp]
  rw [← sum_fiberwise (cell key i z) (key j), ← sum_fiberwise (cell key i z) (key j) μ,
      mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  let s := (cell key i z).filter fun x => key j x = t
  have fact : (∑ x ∈ s, (ν x - μ x) * g (key j x)) = (∑ x ∈ s, (ν x - μ x)) * g t := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [fact, abs_mul, mul_right_comm ε M]
  exact mul_le_mul (h i z j t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (h i z j t))

omit [Fintype Ω] [DecidableEq Z] [Fintype Z] in
theorem assemble_bound (hσ : ∀ j, |σ j| ≤ 1) (a : J × Z → K)
    {M : K} (ha : ∀ u, |a u| ≤ M) (x : Ω) :
    |assemble key σ a x| ≤ Fintype.card J * M := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : J, M := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ j)).trans (ha _)
    _ = _ := by simp

theorem correction_bound [Nonempty J] [Nonempty Z] (hμ : ∀ x, 0 ≤ μ x)
    (hε : 0 ≤ ε) (h : pairError key μ ν ε) (hσ : ∀ j, |σ j| ≤ 1)
    (a : J × Z → K) (M : K) (ha : ∀ u, |a u| ≤ M) (u : J × Z) :
    |correction key μ ν σ a u| ≤ (Fintype.card J * ε) * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (ha (Classical.arbitrary _))
  have hsum : correction key μ ν σ a u =
      ∑ j, σ j * mean key μ (ν-μ) (fun x => a (j,key j x)) u := by
    change mean key μ (ν-μ) (assemble key σ a) u = _
    simp only [mean, assemble, mul_sum, div_eq_mul_inv, ← sum_mul, ← mul_assoc]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x _
    ring
  rw [hsum, mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : J, ε*M := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ j)).trans
        (mean_bound key μ ν hμ hε h j (fun z => a (j,z)) hM (fun z => ha (j,z)) u)
    _ = _ := by simp

/-- One strictly positive multiplier integrates every function reproduced
by the signed sum of conditional expectations. All inequalities are
over the same ordered field as the input masses. -/
theorem weights [Nonempty J] [Nonempty Z] (hμ : ∀ x, 0 ≤ μ x)
    (hε : 0 ≤ ε) (h : pairError key μ ν ε) (hσ : ∀ j, |σ j| ≤ 1)
    (hs : Fintype.card J * ε < 1/2) :
    ∃ w : Ω → K,
      (∀ x, 0 < w x ∧ |w x - 1| ≤ Fintype.card J * ε / (1 - Fintype.card J * ε)) ∧
      ∀ f : Ω → K, assemble key σ (mean key μ μ f) = f →
        (∑ x, ν x * w x * f x) = ∑ x, μ x * f x := by
  let b : J × Z → K := fun u => - mean key μ (ν-μ) (fun _ => 1) u
  have hb : ∀ u, |b u| ≤ ε := by
    intro u
    dsimp only [b]
    rw [abs_neg]
    simpa only [mul_one] using
      mean_bound key μ ν hμ hε h u.1 (fun _ => 1) zero_le_one (fun _ => (abs_one).le) u
  obtain ⟨a, eqn, bd⟩ := bounded_inverse (correction key μ ν σ)
    (Fintype.card J * ε) (by linarith) (correction_bound key μ ν σ hμ hε h hσ) b ε hb
  let w := fun x => 1 + assemble key σ a x
  refine ⟨w, ?_, ?_⟩
  · intro x
    have bnd := assemble_bound key σ hσ a bd x
    rw [← mul_div_assoc] at bnd
    have lt : Fintype.card J * ε / (1 - Fintype.card J * ε) < 1 := by
      rw [div_lt_iff₀ (by linarith : (0:K) < 1 - Fintype.card J * ε)]
      linarith
    change 0 < 1 + assemble key σ a x ∧ |1 + assemble key σ a x - 1| ≤ _
    rw [add_sub_cancel_left]
    exact ⟨by linarith [(abs_lt.mp (bnd.trans_lt lt)).1], bnd⟩
  · have ha : mean key μ (ν-μ) w = -a := by
      funext u
      have he := eqn u
      change a u + mean key μ (ν-μ) (assemble key σ a) u =
        -mean key μ (ν-μ) (fun _ => 1) u at he
      simp only [w, mean, mul_add, sum_add_distrib, add_div, Pi.neg_apply] at he ⊢
      linarith
    intro f hf
    have he := adjoint key μ ν σ f w
    rw [hf, ha] at he
    have haux : assemble key σ (-a) = fun x => 1 - w x := by
      funext x
      simp only [w, assemble, Pi.neg_apply, mul_neg, sum_neg_distrib]
      ring
    rw [haux] at he
    calc
      _ = (∑ x, (ν x - μ x) * w x * f x) + ∑ x, μ x * w x * f x := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [← he, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring

#print axioms adjoint
#print axioms correction_bound
#print axioms weights

end Zhou.Quadrature
