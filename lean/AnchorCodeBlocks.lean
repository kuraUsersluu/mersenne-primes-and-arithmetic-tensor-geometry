import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Exact block counts

A single summand of Vandermonde's identity gives a product lower
bound. Applying it repeatedly counts independent choices of positions
in different blocks.
-/

namespace BinaryAnchor.Code

open Finset

theorem choose_add (a b k l : ℕ) :
    Nat.choose a k * Nat.choose b l ≤ Nat.choose (a+b) (k+l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ =>
    Nat.choose a ij.1 * Nat.choose b ij.2) (fun _ _ => Nat.zero_le _)
    (show (k,l) ∈ Finset.antidiagonal (k+l) by simp)

theorem copies (a b l : ℕ) (h : 2^b ≤ Nat.choose a l) (r : ℕ) :
    2^(b*r) ≤ Nat.choose (a*r) (l*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, pow_add]
    exact (Nat.mul_le_mul ih h).trans (choose_add _ _ _ _)

private theorem tails (j : ℕ) (hj : j < 8) :
    ∃ k l : ℕ, k ≤ 3*j+3 ∧ 2*k + 4*l ≤ j+3 ∧
      2^j < 2^k * Nat.choose (3*j+3-k) l := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨0, 2, by decide⟩

theorem counts {m c : ℕ} (hm : 3*c+3 ≤ m) :
    ∃ k r : ℕ, k ≤ m ∧ 2*(k+2*r) ≤ c+3 ∧ 2^c < 2^k * Nat.choose (m-k) r := by
  let b := c / 8
  let j := c % 8
  have hc : c = 8*b+j := by unfold b j; omega
  obtain ⟨k, l, hk, hl, ht⟩ := tails j (show j < 8 by unfold j; omega)
  refine ⟨k, 2*b+l, by omega, by omega, ?_⟩
  have h := copies 24 8 2 (by decide) b
  calc
    2^c = 2^(8*b) * 2^j := by rw [hc, pow_add]
    _ < 2^(8*b) * (2^k * Nat.choose (3*j+3-k) l) :=
      Nat.mul_lt_mul_of_pos_left ht (by exact Nat.pow_pos (by decide))
    _ = 2^k * (2^(8*b) * Nat.choose (3*j+3-k) l) := by rw [mul_left_comm]
    _ ≤ 2^k * (Nat.choose (24*b) (2*b) * Nat.choose (3*j+3-k) l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ ≤ 2^k * Nat.choose (24*b+(3*j+3-k)) (2*b+l) :=
      Nat.mul_le_mul_left _ (choose_add _ _ _ _)
    _ ≤ 2^k * Nat.choose (m-k) (2*b+l) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

#print axioms copies
#print axioms counts

end BinaryAnchor.Code
