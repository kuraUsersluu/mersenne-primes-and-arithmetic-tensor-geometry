import Mathlib.Algebra.Group.ForwardDiff
import GridProjection

/-!
# The degree lower bound from all queries on a block

The order multiplicities are those of the local alphabets. No pairing,
difference test, or promise on the support of the targets is required.
The cost is total degree in the original responses.
-/

namespace GridBlock
open Polynomial GridDegree

private theorem reverse_diff (P : ℚ[X]) (s r t : ℕ) :
    difference r (fun a => P.eval ((s : ℚ) - a)) t =
    (-1:ℚ)^r * ((fwdDiff (1:ℚ))^[r] P.eval) ((s : ℚ) - t - r) := by
  induction r generalizing t with
  | zero => simp [difference]
  | succ r ih =>
    rw [difference, ih (t+1), ih t, Function.iterate_succ_apply', fwdDiff]
    simp only [Nat.cast_succ, pow_succ]
    rw [show (s:ℚ) - ((t:ℚ)+1) - r = s - t - ((r:ℚ)+1) by ring,
        show (s:ℚ) - t - ((r:ℚ)+1) + 1 = s - t - r by ring]
    ring

theorem highest (P : ℚ[X]) (s : ℕ) :
    difference P.natDegree (fun a => P.eval ((s : ℚ) - a)) 0 =
    (-1:ℚ)^P.natDegree * (P.leadingCoeff * P.natDegree.factorial) := by
  rw [reverse_diff, P.fwdDiff_iter_degree_eq_factorial]
  simp

variable {U I : Finset ℕ} {L : ℕ → ℕ}
variable {d : ℕ} {f : (ℕ → ℕ) → ℚ}

/-- Multiplicities are bounded by M within I. Outside coordinates may
have arbitrary orders and the polynomial must work for all legal targets. -/
theorem block_lower (hI : I ⊆ U) (hL : ∀ i ∈ U, 0 < L i)
    {M : ℕ} (hm : ∀ v, (I.filter fun i => L i = v).card ≤ M)
    (P : ℚ[X]) (hj : P.natDegree ≤ I.card) (hf : Degree U L d f)
    (he : ∀ x, Legal U L x → f x = P.eval (hits I x : ℚ)) :
    P.natDegree + min P.natDegree (min (U.card-P.natDegree) (U.card-M)) ≤ d := by
  by_cases hP : P = 0
  · simp [hP]
  let j := P.natDegree
  let k := min j (min (U.card-j) (U.card-M))
  have hjU : j ≤ U.card := hj.trans (Finset.card_le_card hI)
  have hm' : ∀ v, (I.filter fun i => L i = v).card ≤ min M U.card := by
    intro v
    exact le_min (hm v) ((Finset.card_filter_le _ _).trans (Finset.card_le_card hI))
  obtain ⟨ps,x,g,hp,hk,hs,hg,ha⟩ := project hI hL hj
    (show k ≤ P.natDegree from min_le_left _ _) (by unfold k j at *; omega)
    (by unfold k j at *; omega) hm' hf
  have hdiff : difference ps.length (fun a => P.eval ((I.card : ℚ) - a)) 0 ≠ 0 := by
    rw [hp, highest]
    exact mul_ne_zero (pow_ne_zero _ (by decide))
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hP)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  change j+k ≤ d
  rw [← hk, show j = ps.length by exact hp.symm]
  apply lower_bound ps hs _ hdiff hg
  intro xs hv
  obtain ⟨hx,eq,hn⟩ := ha xs hv
  rw [eq, he _ hx]
  apply congrArg P.eval
  exact eq_sub_of_add_eq (by exact_mod_cast hn)

/-- All nonconstant single-block thresholds have the same lower bound,
even when every order in the block is equal. -/
theorem threshold_lower (hI : I ⊆ U) (hL : ∀ i ∈ U, 0 < L i)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ I.card) (hf : Degree U L d f)
    (he : ∀ x, Legal U L x → f x = if r ≤ hits I x then 1 else 0) :
    min (2*I.card) U.card ≤ d := by
  have hIU := Finset.card_le_card hI
  let k := min I.card (U.card - I.card)
  have hm (v : ℕ) : (I.filter fun i => L i = v).card ≤ I.card := Finset.card_filter_le _ _
  obtain ⟨ps,x,g,hp,hk,hs,hg,ha⟩ := project hI hL le_rfl
    (show k ≤ I.card from min_le_left _ _) (by unfold k; omega) (by unfold k; omega) hm hf
  rw [show min (2*I.card) U.card = ps.length + pairs ps by rw [hp,hk]; unfold k; omega]
  apply threshold_bound ps hs r hr (by omega) hg
  intro xs hv
  obtain ⟨hx,eq,hn⟩ := ha xs hv
  rw [eq, he _ hx, hp]
  split <;> split <;> first | rfl | omega

#print axioms highest
#print axioms block_lower
#print axioms threshold_lower

end GridBlock
