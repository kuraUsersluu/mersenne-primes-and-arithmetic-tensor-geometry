import GridExpansion
import GridRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Nonzero indicators and their weighted sum

In each coordinate a single legal probe can be altered to any other
nonzero class. Its change in the response is the difference of the two
match indicators. Summing over ordered pairs gives the quadratic formula.
Summing the changes from a single reference probe gives the linear mean.
-/

namespace GridBlock

open Finset
variable {U : Finset ℕ} {L : ℕ → ℕ} {i : ℕ}

private def matchAt (i t : ℕ) (x : ℕ → ℕ) : ℚ :=
  if t + 1 = x i then 1 else 0

private theorem one_match (i n : ℕ) (x : ℕ → ℕ) (hx : x i ≤ n) :
    ∑ a ∈ range n, matchAt i a x = flag i x := by
  by_cases h : x i = 0
  · simp [matchAt, flag, h]
  rw [sum_eq_single_of_mem (x i - 1) (mem_range.mpr (by omega))]
  · simp [matchAt, flag, h, show x i - 1 + 1 = x i by omega]
  · intro a _ ha
    exact if_neg (by omega : ¬a + 1 = x i)

private theorem difference (hL : ∀ i ∈ U, 0 < L i) (hi : i ∈ U)
    {a b : ℕ} (ha : a < L i) (hb : b < L i) :
    Represents U L 1 (fun x => matchAt i a x - matchAt i b x) := by
  let u (t : ℕ) := Function.update (fun _ : ℕ => 0) i t
  have hu (t : ℕ) (ht : t < L i) : Probe U L (u t) := by
    intro q hq
    by_cases h : q = i
    · subst q
      simpa [u] using ht
    · simpa [u, Function.update_of_ne h] using hL q hq
  apply ((Represents.probe (hu a ha)).sub (Represents.probe (hu b hb))).congr
  intro x _
  unfold answers
  rw [← sum_sub_distrib, sum_eq_single_of_mem i hi]
  · simp [u, matchAt]
  · intro q _ hq
    simp [u, Function.update_of_ne hq]

/-- Each ordered pair contributes the square of the difference. There are
two orientations and L i − 1 partners for the unique matching class. -/
theorem indicator (hL : ∀ i ∈ U, 0 < L i) (hi : i ∈ U) (hi' : 2 ≤ L i) :
    Represents U L 2 (flag i) := by
  let D (a b : ℕ) (x : ℕ → ℕ) := matchAt i a x - matchAt i b x
  have h : Represents U L 2
      (fun x => ∑ a ∈ range (L i), ∑ b ∈ range (L i), D a b x ^ 2) := by
    apply Represents.sum
    intro a ha
    apply Represents.sum
    intro b hb
    exact (difference hL hi (mem_range.mp ha) (mem_range.mp hb)).pow 2
  apply (h.scale (2 * ((L i : ℚ) - 1))⁻¹).congr
  intro x hx
  have hm := one_match i (L i) x (hx _ hi)
  have hs (a : ℕ) : matchAt i a x ^ 2 = matchAt i a x := by
    unfold matchAt
    split <;> simp
  have hf : flag i x ^ 2 = flag i x := by
    unfold flag
    split <;> simp
  have hn : 2 * ((L i : ℚ) - 1) ≠ 0 := by
    exact mul_ne_zero (by decide) (sub_ne_zero.mpr (by exact_mod_cast (by omega : L i ≠ 1)))
  apply (mul_left_cancel₀ hn)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  simp only [D, sub_sq, hs, sum_add_distrib, sum_sub_distrib, ← mul_sum, hm,
    sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  linear_combination -2 * hf

def weights (L : ℕ → ℕ) (i : ℕ) : ℚ := (L i : ℚ)⁻¹

theorem weights_pos {i : ℕ} (h : 0 < L i) : 0 < weights L i :=
  inv_pos.mpr (Nat.cast_pos.mpr h)

/-- Add to the all-first-class probe the average change produced by
varying a single coordinate, summed over all free coordinates. -/
theorem mean (hL : ∀ i ∈ U, 0 < L i) :
    Represents U L 1 (weighted U (weights L)) := by
  have h : Represents U L 1
      (fun x => ∑ i ∈ U, weights L i *
        ∑ t ∈ range (L i), (matchAt i t x - matchAt i 0 x)) := by
    apply Represents.sum
    intro i hi
    apply Represents.scale
    apply Represents.sum
    exact fun t ht => difference hL hi (mem_range.mp ht) (hL i hi)
  apply ((Represents.probe (u := fun _ => 0) hL).add h).congr
  intro x hx
  change (∑ i ∈ U, matchAt i 0 x) + _ = _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hn : (L i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hL _ hi).ne'
  rw [sum_sub_distrib, one_match i _ x (hx i hi), sum_const, card_range, nsmul_eq_mul,
    weights, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn]
  ring

/-- With the matched class on one coordinate fixed in the probe,
subtract its average over all nonzero classes. -/
private theorem centered (hL : ∀ i ∈ U, 0 < L i) (hi : i ∈ U) {a : ℕ} (ha : a < L i) :
    Represents U L 1 (fun x => matchAt i a x - weights L i * flag i x) := by
  have h : Represents U L 1 (fun x => ∑ t ∈ range (L i), (matchAt i a x - matchAt i t x)) := by
    apply Represents.sum
    exact fun t ht => difference hL hi ha (mem_range.mp ht)
  apply (h.scale (weights L i)).congr
  intro x hx
  have hn : (L i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hL _ hi).ne'
  rw [sum_sub_distrib, one_match i _ x (hx i hi), sum_const, card_range, nsmul_eq_mul,
    weights, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- On the full set of coordinates, an affine combination can keep the
chosen matches on I and replace all others by their average. -/
theorem mixed (hL : ∀ i ∈ U, 0 < L i) {I : Finset ℕ} (hI : I ⊆ U)
    {u : ℕ → ℕ} (hu : Probe I L u) :
    Represents U L 1 (fun x => answers I u x + weighted (U \ I) (weights L) x) := by
  have h : Represents U L 1 (fun x =>
      ∑ i ∈ I, (matchAt i (u i) x - weights L i * flag i x)) := by
    apply Represents.sum
    exact fun i hi => centered hL (hI hi) (hu i hi)
  apply (h.add (mean hL)).congr
  intro x _
  have hsum : weighted (U \ I) (weights L) x + weighted I (weights L) x =
      weighted U (weights L) x := sum_sdiff hI
  rw [← hsum, sum_sub_distrib]
  change answers I u x - weighted I (weights L) x + _ = _
  ring

#print axioms mixed
#print axioms indicator
#print axioms mean

end GridBlock
