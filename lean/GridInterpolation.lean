import GridBlock
import GridPromise
import Mathlib.LinearAlgebra.Lagrange

/-!
# Exact minimum total degree for the centered query model

The menu and polynomial are fixed before the target is quantified.
V is the full set of coordinates, U the free ones and I the free
coordinates of the block. L i is the number of allowed nonzero probes
at i. The interpolant uses only values from 0 through |I|.
-/

namespace GridBlock
open Finset Polynomial

noncomputable def interpolant (s : ℕ) (F : ℕ → ℚ) : ℚ[X] :=
  Lagrange.interpolate (range (s+1)) (fun n => (n : ℚ)) F

private theorem nodes (s : ℕ) :
    Set.InjOn (fun n : ℕ => (n : ℚ)) (↑(range (s+1)) : Set ℕ) :=
  fun _ _ _ _ h => Nat.cast_injective h

theorem interpolate_hit (I : Finset ℕ) (F : ℕ → ℚ) (x : ℕ → ℕ) :
    (interpolant I.card F).eval (hits I x : ℚ) = F (hits I x) := by
  exact Lagrange.eval_interpolate_at_node F (nodes I.card)
    (mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)))

theorem interpolate_degree (s : ℕ) (F : ℕ → ℚ) :
    (interpolant s F).natDegree ≤ s := by
  apply natDegree_le_of_degree_le
  simpa only [card_range, Nat.add_sub_cancel] using Lagrange.degree_interpolate_le F (nodes s)

variable {V U I : Finset ℕ} {L : ℕ → ℕ} {d : ℕ}

/-- A rational polynomial in a list of centered responses, with no
zero entries in any probe and every promised nonzero class permitted. -/
def reads (V U I : Finset ℕ) (L : ℕ → ℕ) (d : ℕ) (F : ℕ → ℚ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → ℕ → ℕ), (∀ i, Probe V L (u i)) ∧
    ∃ P : MvPolynomial (Fin k) ℚ, P.totalDegree ≤ d ∧
      ∀ x, Admissible V U L x →
        MvPolynomial.eval (fun i => response V L (u i) x) P = F (hits I x)

private theorem reduction (hU : U ⊆ V) (hI : I ⊆ U) (hL : ∀ i ∈ V, 2 ≤ L i)
    (F : ℕ → ℚ) :
    reads V U I L d F ↔ Represents U L d (fun x => F (hits I x)) :=
  centered_iff.symm.trans (promise_iff hU (fun i hi => by have := hL i hi; omega) hI F)

/-- The full degree formula, including constant functions. -/
theorem minimum (hU : U ⊆ V) (hI : I ⊆ U) (hL : ∀ i ∈ V, 2 ≤ L i) (F : ℕ → ℚ) :
    let j := (interpolant I.card F).natDegree
    reads V U I L d F ↔ j + min j (min (U.card-j) (U.card-multiplicity I L)) ≤ d := by
  have h := block_iff (d := d) hI (fun i hi => hL i (hU hi))
    (interpolant I.card F) (interpolate_degree _ _)
  simp_rw [interpolate_hit] at h
  exact (reduction hU hI hL F).trans h

/-- The multiplicity correction disappears for all nonconstant thresholds. -/
theorem threshold (hU : U ⊆ V) (hI : I ⊆ U) (hL : ∀ i ∈ V, 2 ≤ L i)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ I.card) :
    reads V U I L d (fun n => if r ≤ n then 1 else 0) ↔ min (2*I.card) U.card ≤ d :=
  (reduction hU hI hL _).trans
    (threshold_iff hI (fun i hi => hL i (hU hi)) r hr hr')

#print axioms interpolate_hit
#print axioms interpolate_degree
#print axioms minimum
#print axioms threshold

end GridBlock
