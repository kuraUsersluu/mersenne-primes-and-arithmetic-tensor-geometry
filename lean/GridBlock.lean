import GridUpper
import GridPolynomial
import GridExpressions

/-!
# Exact degree for functions of one block count

Here L i = mᵢ − 1. The finite family of free coordinates is U and
the block is I ⊆ U. Nonzero classes at each coordinate may be numbered
in any order. The polynomial is evaluated at the number of hits in I.
-/

open Finset Polynomial
namespace GridBlock

variable {U I : Finset ℕ} {L : ℕ → ℕ} {d : ℕ}

/-- Largest number of occurrences in the block of one alphabet size. -/
def multiplicity (I : Finset ℕ) (L : ℕ → ℕ) : ℕ :=
  I.sup fun a => (I.filter fun i => L i = L a).card

theorem bounded (I : Finset ℕ) (L : ℕ → ℕ) (v : ℕ) :
    (I.filter fun i => L i = v).card ≤ multiplicity I L := by
  rcases (I.filter fun i => L i = v).eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  · obtain ⟨hi,hv⟩ := mem_filter.mp ha
    rw [← hv]
    exact le_sup (f := fun a => (I.filter fun i => L i = L a).card) hi

private theorem attained (hL : ∀ i ∈ U, 2 ≤ L i) (hI : I ⊆ U) :
    ∃ (S : Finset ℕ) (a : ℕ), S ⊆ I ∧ 0 < a ∧
      (∀ i ∈ S, L i = a) ∧ S.card = multiplicity I L := by
  rcases I.eq_empty_or_nonempty with hi|hi
  · subst I
    exact ⟨∅,1,by simp [multiplicity]⟩
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup I hi (fun a => (I.filter fun i => L i = L a).card)
  exact ⟨_, L i, filter_subset _ _, by have := hL _ (hI hi); omega,
    fun _ h => (mem_filter.mp h).2, he.symm⟩

/-- Exact degree for polynomials of degree at most the block size.
This applies to an arbitrary function on {0,…,|I|} through its interpolant. -/
theorem block_iff (hI : I ⊆ U) (hL : ∀ i ∈ U, 2 ≤ L i)
    (P : ℚ[X]) (hj : P.natDegree ≤ I.card) :
    Represents U L d (fun x => P.eval (hits I x : ℚ)) ↔
      P.natDegree + min P.natDegree
        (min (U.card - P.natDegree) (U.card - multiplicity I L)) ≤ d := by
  constructor
  · rintro ⟨_,hf,he⟩
    exact block_lower hI (fun i hi => by have := hL i hi; omega) (bounded I L) P hj hf he
  · intro h
    obtain ⟨S,a,hs,ha,he,hc⟩ := attained hL hI
    have hb := repeated hL hI hs ha he P
    rw [hc] at hb
    have := hj.trans (card_le_card hI)
    by_cases h₁ : 2*P.natDegree ≤ d
    · exact ((quadratic hL hI).polynomial P).mono h₁
    by_cases h₂ : U.card ≤ d
    · exact (universal hL hI (fun n => P.eval (n : ℚ))).mono h₂
    exact hb.mono (by omega)

/-- No restriction on order multiplicities is needed for thresholds. -/
theorem threshold_iff (hI : I ⊆ U) (hL : ∀ i ∈ U, 2 ≤ L i)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ I.card) :
    Represents U L d (fun x => if r ≤ hits I x then 1 else 0) ↔
      min (2*I.card) U.card ≤ d := by
  constructor
  · rintro ⟨_,hf,he⟩
    exact threshold_lower hI (fun i hi => by have := hL i hi; omega) r hr hr' hf he
  · intro h
    let F (n : ℕ) : ℚ := if r ≤ n then 1 else 0
    by_cases hU : U.card ≤ d
    · exact (universal hL hI F).mono hU
    obtain ⟨c,he⟩ := on_flags I F
    change Represents U L d (fun x => F (hits I x))
    simp_rw [he]
    apply Represents.sum
    intro S hs
    have hi := mem_powerset.mp hs
    have := card_le_card hi
    exact ((product hL (hi.trans hI)).scale _).mono (by omega)

#print axioms bounded
#print axioms block_iff
#print axioms threshold_iff

end GridBlock
