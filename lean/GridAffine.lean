import GridFlags

/-!
# Degree with a common linear term and exceptional coordinates

Each exceptional coordinate contributes at most one extra degree in a
product of any length, since the square of its flag is the same flag.
-/

namespace GridBlock
open Finset Polynomial

variable {U S R : Finset ℕ} {L : ℕ → ℕ} {g : (ℕ → ℕ) → ℚ}

private theorem positive (hL : ∀ i ∈ U, 2 ≤ L i) (i : ℕ) (hi : i ∈ U) : 0 < L i :=
  Nat.lt_trans (by decide) (Nat.lt_of_succ_le (hL i hi))

theorem product (hL : ∀ i ∈ U, 2 ≤ L i) (hS : S ⊆ U) :
    Represents U L (2*S.card) (monomial S) := by
  induction S using Finset.induction_on with
  | empty =>
    apply (Represents.const 1).congr
    intro x _
    simp [monomial]
  | @insert i S hi ih =>
    have hm := insert_subset_iff.mp hS
    rw [card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm]
    apply ((indicator (positive hL) hm.1 (hL i hm.1)).mul (ih hm.2)).congr
    intro x _
    simp [monomial, hi]

private theorem insert_flag (S : Finset ℕ) (i : ℕ) (x : ℕ → ℕ) :
    flag i x * monomial S x = monomial (insert i S) x := by
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h]
    by_cases hz : x i = 0
    · have hf : flag i x = 0 := if_pos hz
      have hm : monomial S x = 0 := prod_eq_zero h hf
      rw [hm, mul_zero]
    · simp [flag, hz]
  · rw [monomial, monomial, prod_insert h]

private theorem power_times_product (hL : ∀ i ∈ U, 2 ≤ L i)
    (hR : R ⊆ U) (hg : Represents U L 1 g) (c : ℕ → ℚ)
    (n : ℕ) (hS : S ⊆ R) :
    Represents U L (n + S.card + R.card)
      (fun x => (g x + weighted R c x)^n * monomial S x) := by
  induction n generalizing S with
  | zero =>
    simp only [pow_zero, one_mul]
    have hs := card_le_card hS
    exact (product hL (hS.trans hR)).mono (by omega)
  | succ n ih =>
    have h0 := hg.mul (ih hS)
    have h1 := h0.mono (show 1 + (n + S.card + R.card) ≤ n+1 + S.card + R.card by omega)
    let f := fun x => (g x + weighted R c x)^n
    have hx : Represents U L (n+1 + S.card + R.card)
        (fun x => ∑ i ∈ R, c i * (f x * monomial (insert i S) x)) := by
      apply Represents.sum
      intro i hi
      have hs := card_insert_le i S
      exact ((ih (insert_subset_iff.mpr ⟨hi, hS⟩)).scale _).mono (by omega)
    apply (h1.add hx).congr
    intro x _
    rw [pow_succ', add_mul, add_mul, mul_assoc (g x)]
    congr 1
    change _ = (∑ i ∈ R, c i * flag i x) * f x * monomial S x
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← insert_flag]
    ring

theorem affine_power (hL : ∀ i ∈ U, 2 ≤ L i)
    (hR : R ⊆ U) (hg : Represents U L 1 g) (c : ℕ → ℚ) (n : ℕ) :
    Represents U L (n + R.card) (fun x => (g x + weighted R c x)^n) := by
  simpa only [monomial, prod_empty, mul_one, card_empty, add_zero] using
    power_times_product hL hR hg c n (empty_subset R)

theorem affine_polynomial (hL : ∀ i ∈ U, 2 ≤ L i)
    (hR : R ⊆ U) (hg : Represents U L 1 g) (c : ℕ → ℚ) (P : ℚ[X]) :
    Represents U L (P.natDegree + R.card)
      (fun x => P.eval (g x + weighted R c x)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply Represents.sum
  intro i hi
  apply ((affine_power hL hR hg c i).scale _).mono
  have := mem_range.mp hi
  omega

#print axioms product
#print axioms affine_power
#print axioms affine_polynomial

end GridBlock
