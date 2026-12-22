import GridAffine

/-!
# Constructing the three degree bounds for a single block

Degree N for all functions of a count admits a direct proof. For a
subset S, raise the weighted sum restricted to S to the power |S|.
It costs at most |S| + |U \ S| by the exceptional-coordinate bound.
Its squarefree expansion has a nonzero coefficient at S itself.
Induction on |S| allows us to isolate this term.
-/

namespace GridBlock

open Finset Polynomial

variable {U I S : Finset ℕ} {L : ℕ → ℕ}

private theorem pos (hL : ∀ i ∈ U, 2 ≤ L i) (i : ℕ) (hi : i ∈ U) : 0 < L i :=
  lt_of_lt_of_le (by decide : 0 < 2) (hL i hi)

private theorem restricted_power (hL : ∀ i ∈ U, 2 ≤ L i) (hs : S ⊆ U) :
    Represents U L U.card (fun x => weighted S (weights L) x ^ S.card) := by
  have h := affine_power hL (sdiff_subset : U \ S ⊆ U) (mean (pos hL))
    (fun i => - weights L i) S.card
  rw [card_sdiff_of_subset hs, Nat.add_sub_of_le (card_le_card hs)] at h
  apply h.congr
  intro x _
  have eq : weighted (U \ S) (weights L) x + weighted S (weights L) x =
      weighted U (weights L) x := sum_sdiff hs
  rw [← eq]
  have hn : weighted (U \ S) (fun i => - weights L i) x = -weighted (U \ S) (weights L) x := by
    simp [weighted, neg_mul, sum_neg_distrib]
  rw [hn, add_comm _ (weighted S (weights L) x), add_assoc, add_neg_cancel, add_zero]

theorem monomial_upper (hL : ∀ i ∈ U, 2 ≤ L i) (hs : S ⊆ U) :
    Represents U L U.card (monomial S) := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    obtain ⟨c,hc,he⟩ := expansion S (weights L) fun i hi => weights_pos (pos hL i (hs hi))
    have hsum : Represents U L U.card
        (fun x => ∑ T ∈ S.powerset.erase S, c T * monomial T x) := by
      apply Represents.sum
      intro T ht
      obtain ⟨hne,ht⟩ := mem_erase.mp ht
      have hsub := mem_powerset.mp ht
      exact (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩) (hsub.trans hs)).scale (c T)
    apply (((restricted_power hL hs).sub hsum).scale (c S)⁻¹).congr
    intro x _
    rw [he, ← add_sum_erase _ _ (mem_powerset.mpr (Subset.rfl : S ⊆ S)),
      add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem universal (hL : ∀ i ∈ U, 2 ≤ L i) (hI : I ⊆ U) (F : ℕ → ℚ) :
    Represents U L U.card (fun x => F (hits I x)) := by
  obtain ⟨c,hc⟩ := on_flags I F
  simp_rw [hc]
  apply Represents.sum
  exact fun S hs => (monomial_upper hL ((mem_powerset.mp hs).trans hI)).scale _

theorem hits_eq (I : Finset ℕ) (x : ℕ → ℕ) :
    (hits I x : ℚ) = (I.card : ℚ) - ∑ i ∈ I, flag i x := by
  have h : (occupied I x : ℚ) = ∑ i ∈ I, flag i x := by
    simp [occupied, flag, Nat.cast_sum]
  rw [← h]
  apply eq_sub_of_add_eq
  exact_mod_cast partition I x

theorem quadratic (hL : ∀ i ∈ U, 2 ≤ L i) (hI : I ⊆ U) :
    Represents U L 2 (fun x => (hits I x : ℚ)) := by
  simp_rw [hits_eq]
  apply (Represents.const _).sub
  apply Represents.sum
  exact fun i hi => indicator (pos hL) (hI hi) (hL _ (hI hi))

/-- A block with a common alphabet size on S has an affine expression
for its count except for the flags on the complement of S in U. -/
theorem repeated (hL : ∀ i ∈ U, 2 ≤ L i) (hI : I ⊆ U) (hs : S ⊆ I)
    {a : ℕ} (ha : 0 < a) (he : ∀ i ∈ S, L i = a) (P : ℚ[X]) :
    Represents U L (P.natDegree + (U.card - S.card))
      (fun x => P.eval (hits I x : ℚ)) := by
  let c (i : ℕ) : ℚ := a * weights L i - if i ∈ I then 1 else 0
  have hsU := hs.trans hI
  have h := affine_polynomial hL (sdiff_subset : U \ S ⊆ U)
    ((Represents.const (I.card : ℚ)).sub ((mean (pos hL)).scale (a : ℚ))) c P
  rw [card_sdiff_of_subset hsU] at h
  apply h.congr
  intro x _
  have hz : weighted S c x = 0 := by
    apply sum_eq_zero
    intro i hi
    have h0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    simp [c, hs hi, weights, he i hi, mul_inv_cancel₀ h0]
  have hco : weighted (U \ S) c x + weighted S c x = weighted U c x := sum_sdiff hsU
  rw [hz, add_zero] at hco
  have hsum : (∑ i ∈ U, (if i ∈ I then (1:ℚ) else 0) * flag i x) = ∑ i ∈ I, flag i x := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr hI]
  have hall : weighted U c x = a * weighted U (weights L) x - ∑ i ∈ I, flag i x := by
    unfold weighted
    simp only [c, sub_mul, sum_sub_distrib, hsum, mul_assoc, ← mul_sum]
  rw [hco, hall, hits_eq]
  congr 1
  ring

#print axioms monomial_upper
#print axioms universal
#print axioms quadratic
#print axioms repeated

end GridBlock
