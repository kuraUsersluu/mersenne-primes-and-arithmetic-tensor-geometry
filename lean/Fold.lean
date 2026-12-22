import Early

/-! Exact Lucas–Lehmer reduction by folding at bit p, for M_p = 2^p - 1. -/

namespace Fold
open Zhou Early

/-- Fold x² once and correct the result after subtracting 2. -/
def fold (p x : Nat) : Nat :=
  let m := M p
  let a := x * x
  let b := (a &&& m) + (a >>> p)
  if b < 2 then b + m - 2 else if m+1 < b then b - m - 2 else b - 2

/-- Iterate from an arbitrary checkpoint. -/
def iter (p x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => fold p (iter p x n)

private theorem lower {p : Nat} (hp : 3 ≤ p) : 7 ≤ M p := by
  have hh : 8 ≤ 2^p := Nat.pow_le_pow_right (show 0 < 2 by decide) hp
  unfold M
  omega

private theorem normalize {b m : Nat} (hm : 2 ≤ m) (hb : b < 2*m) :
    (if b < 2 then b + m - 2 else if m+1 < b then b - m - 2 else b - 2)
      = (b + (m-2)) % m := by
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show b + (m-2) = b-2 + m by omega, Nat.add_mod_right]
    split
    · rw [show b-2 = (b-m-2)+m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]

theorem fold_eq {p x : Nat} (hp : 3 ≤ p) (hx : x < M p) :
    fold p x = (x^2 + (M p - 2)) % M p := by
  have hm := lower hp
  have hpow : 2^p = M p + 1 := by
    have h := Nat.two_pow_pos p
    unfold M
    omega
  have hlt : x * x / 2^p < M p := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mpr
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt hx))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hlow := Nat.mod_lt (x*x) (Nat.two_pow_pos p)
  have hb : x*x % 2^p + x*x / 2^p < 2 * M p := by omega
  have hh : x*x % 2^p + x*x / 2^p + M p * (x*x / 2^p) = x*x := by
    have h := Nat.mod_add_div (x*x) (2^p)
    have he : 2^p * (x*x / 2^p) = M p * (x*x / 2^p) + x*x / 2^p := by
      conv => lhs; arg 1; rw [hpow]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hmask : x*x &&& M p = x*x % 2^p := Nat.and_two_pow_sub_one_eq_mod _ _
  unfold fold
  dsimp only
  rw [hmask, Nat.shiftRight_eq_div_pow, normalize (by omega) hb, Nat.pow_two]
  conv => rhs; arg 1; arg 1; rw [← hh]
  rw [Nat.add_right_comm _ (M p * _), Nat.add_mul_mod_self_left]

theorem fold_lt {p x : Nat} (hp : 3 ≤ p) (hx : x < M p) :
    fold p x < M p := by
  rw [fold_eq hp hx]
  exact Nat.mod_lt _ (by have := lower hp; omega)

theorem residue_lt {p : Nat} (hp : 3 ≤ p) (j : Nat) : residue (M p) j < M p := by
  have hm : 0 < M p := by have := lower hp; omega
  cases j <;> rw [residue] <;> exact Nat.mod_lt _ hm

theorem fold_residue {p : Nat} (hp : 3 ≤ p) (j : Nat) :
    fold p (residue (M p) j) = residue (M p) (j+1) := by
  rw [fold_eq hp (residue_lt hp j), residue.eq_2 (M p) j]

theorem iter_residue {p : Nat} (hp : 3 ≤ p) (j n : Nat) :
    iter p (residue (M p) j) n = residue (M p) (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, fold_residue hp, Nat.add_assoc]

theorem iter_start {p : Nat} (hp : 3 ≤ p) (n : Nat) :
    iter p 4 n = residue (M p) n := by
  have hh := iter_residue hp 0 n
  rw [Nat.zero_add, residue, Nat.mod_eq_of_lt (by have := lower hp; omega)] at hh
  exact hh

theorem iter_add (p x j n : Nat) : iter p x (j+n) = iter p (iter p x j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, iter, ih, iter.eq_2 p (iter p x j) n]

theorem checkpoint {p x y j n : Nat} (hp : 3 ≤ p)
    (start : residue (M p) j = x) (stop : iter p x n = y) :
    residue (M p) (j+n) = y := by
  rw [← iter_residue hp, start, stop]

#print axioms fold_eq
#print axioms fold_lt
#print axioms iter_residue
#print axioms iter_start
#print axioms iter_add
#print axioms checkpoint

example : fold 3 0 = 5 := by decide +kernel
example : fold 3 1 = 6 := by decide +kernel
example : fold 3 4 = 0 := by decide +kernel
example : fold 3 6 = 6 := by decide +kernel
example : fold 5 23 = 0 := by decide +kernel
example : fold 5 29 = 2 := by decide +kernel
example : iter 13 4 11 = 0 := by decide +kernel
example : iter 11 4 9 = 1736 := by decide +kernel

end Fold
