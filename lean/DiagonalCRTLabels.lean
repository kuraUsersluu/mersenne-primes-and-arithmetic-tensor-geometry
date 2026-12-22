import DiagonalCRTBox
import DiagonalCRTSize
import DiagonalCRTSums

/-!
# One table for every subset

This is the finite construction for Q₀. We assume that the sampled
integers u avoid the specified relations at the primes in G. The
averaging argument in the paper supplies such samples and the lower
bound on the number of primes in G.
-/

namespace Zhou.DiagonalCRT

open Finset

variable {H d U : ℕ} {u : Fin H → ℕ} {C G : Finset ℕ} {p : ℕ → ℕ}

/-- The same distinct labels serve both lists. The bounds on their
number and size are the finite bounds before taking logarithms.
The conclusion quantifies over S only after the list has been fixed. -/
theorem exists_labels (hd : 2 ≤ d) (hU : 1 ≤ U)
    (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2) (hG : G ⊆ C) (hne : G.Nonempty)
    (hQ : PowerCondition G p) (hu : ∀ x, Odd (u x) ∧ u x ≤ U)
    (hunit : ∀ q ∈ C, ∀ x, q.Coprime (u x)) (havoid : Avoids G p u d) :
    ∃ N : ℕ, 1 ≤ N ∧ d^H ≤ (H * (d-1)^2 + 1) * N ∧ N ≤ d^H ∧
      ∃ r : Fin N → ℕ, Function.Injective r ∧
        (∀ i, 0 < r i ∧ Odd (r i) ∧ (r i).Coprime (∏ q ∈ C, q) ∧
          r i ≤ U^(12 * (d-1) * H)) ∧
        Separated G p r r ∧
        (∀ q ∈ G, ∀ i j h, Y p r r 1 q i j h = 0) ∧
        ∀ S ⊆ G, ∃ v : ℕ, Realizes C S p r r v := by
  obtain ⟨N, hlo, hhi, a, hinj, hd', hnorm⟩ := large_sphere H d
  have hN : 1 ≤ N := by
    have hpos : 0 < d^H := Nat.pow_pos (by omega)
    by_contra! hz
    rw [show N = 0 by omega, mul_zero] at hlo
    exact (Nat.not_le_of_gt hpos) hlo
  let b := fun i => label u (a i)
  let r := fun i => b i ^ 12
  have hco : ∀ q ∈ C, ∀ i, q.Coprime (b i) :=
    fun q hq i => label_coprime (hunit q hq) (a i)
  have hprod : ∀ q ∈ C, ∀ i, ¬q ∣ b i ∧ ¬q ∣ b i := by
    intro q hq i
    have h := (hp q hq).1.coprime_iff_not_dvd.mp (hco q hq i)
    exact ⟨h, h⟩
  have hs := havoid.separates (fun q hq => hunit q (hG hq)) hinj hd' hnorm
  have hsep : Separated G p r r := twelfth_separated.mpr hs
  have ht := twelfth_powers hp hG hQ hprod hs
  refine ⟨N, hN, hlo, hhi, r, (hsep.injective hne).1, ?_, hsep, ht⟩
  intro i
  have ho : Odd (r i) := label_odd (fun x => (hu x).1) (a i)
  have hc : (r i).Coprime (∏ q ∈ C, q) :=
    Nat.coprime_prod_right_iff.mpr fun q hq => ((hco q hq i).pow_right 12).symm
  exact ⟨ho.pos, ho, hc, label_bound hU (fun x => (hu x).2) (hd' i)⟩

section Counts

variable {ι : Type*} [DecidableEq ι] [Nonempty ι]
  {r s : ι → ℕ} {v w : ℕ} {S T : Finset ℕ}
  (K : Type*) [Field K] [CharZero K]

/-- On the entire candidate set two realized arrays are equal exactly
when the chosen subsets have the same cardinality. -/
theorem Realizes.centered_eq_iff (hv : Realizes C S p r s v) (hw : Realizes C T p r s w)
    (m : ℕ → ℕ) :
    centered K C m p r s v = centered K C m p r s w ↔ S.card = T.card := by
  constructor
  · intro he
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have h := hv.total_difference K m i i i
    rw [he, hw.total_difference K m i i i] at h
    simpa using h.symm
  · intro he
    funext i j h
    rw [sub_eq_iff_eq_add.mp (hv.total_difference K m i j h),
      sub_eq_iff_eq_add.mp (hw.total_difference K m i j h), he]

/-- All |G|+1 sizes occur. Each size gives a different centered array
even if there are initial hits outside G. -/
theorem distinct_arrays (m : ℕ → ℕ)
    (hall : ∀ S ⊆ G, ∃ v : ℕ, Realizes C S p r s v) :
    ∃ v : Fin (G.card+1) → ℕ,
      (∀ k, ∃ S ⊆ G, S.card = k.val ∧ Realizes C S p r s (v k)) ∧
      Function.Injective (fun k => centered K C m p r s (v k)) := by
  have choose : ∀ k : Fin (G.card+1), ∃ v : ℕ,
      ∃ S ⊆ G, S.card = k.val ∧ Realizes C S p r s v := by
    intro k
    obtain ⟨S, hs, hes⟩ := exists_subset_card_eq (Nat.le_of_lt_succ k.isLt)
    obtain ⟨v, hv⟩ := hall S hs
    exact ⟨v, S, hs, hes, hv⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice choose
  refine ⟨v, hv, ?_⟩
  intro i j he
  obtain ⟨S, _, hi, hi'⟩ := hv i
  obtain ⟨T, _, hj, hj'⟩ := hv j
  exact Fin.ext (hi.symm.trans (((hi'.centered_eq_iff K hj' m).mp he).trans hj))

end Counts

#print axioms exists_labels
#print axioms Realizes.centered_eq_iff
#print axioms distinct_arrays

end Zhou.DiagonalCRT
