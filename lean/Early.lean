import Batch
import QuadraticLL

/-! Lucas–Lehmer with modular reduction and exact lists in Zhou's first three blocks. -/

namespace Early

open Zhou QuadraticLL

def residue (m : Nat) : Nat → Nat
  | 0 => 4 % m
  | j+1 => ((residue m j)^2 + (m-2)) % m

def test (p : Nat) : Bool := residue (M p) (p-2) == 0

theorem residue_eq {m : Nat} (hm : 2 ≤ m) (j : Nat) : residue m j = s j % m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (Batch.s_mod_three s rfl (fun _ => rfl) j).1
    have hsq : 16 ≤ (s j)^2 := Nat.pow_le_pow_left h 2
    rw [residue, s, ih]
    calc
      ((s j % m)^2 + (m-2)) % m = ((s j % m)^2 % m + (m-2)) % m :=
        (Nat.mod_add_mod _ _ _).symm
      _ = ((s j)^2 % m + (m-2)) % m := by rw [← Nat.pow_mod]
      _ = ((s j)^2 + (m-2)) % m := Nat.mod_add_mod _ _ _
      _ = ((s j)^2-2) % m := by
        rw [show (s j)^2 + (m-2) = (s j)^2-2+m by omega, Nat.add_mod_right]

theorem hit_eq_test {p : Nat} (hp : 2 < p) : hit p = test p := by
  have hm : 2 ≤ M p := by
    have hh : 8 ≤ 2^p := Nat.pow_le_pow_right (show 0 < 2 by decide) hp
    unfold M
    omega
  apply Bool.eq_iff_iff.mpr
  rw [test, beq_iff_eq, residue_eq hm, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    exact primeMersenne hp ((Batch.hit_prime _).mp h)
  · intro hd
    cases h : hit p with
    | true => rfl
    | false =>
      have hc := Batch.miss_coprime s rfl (fun _ => rfl) primeDivisor hp
        (Nat.le_refl p) (by omega) (Nat.le_refl p) h
      have he : M p = 1 := hc.eq_one_of_dvd hd
      omega

theorem block_test (j : Nat) : (block j).filter hit = (block j).filter test := by
  apply List.filter_congr
  intro p hp
  have h2 : 2 ≤ Y j := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.two_pow_pos j)
  exact hit_eq_test (Nat.lt_of_le_of_lt h2 ((mem_block p j).mp hp).1)

theorem list_zero : (block 0).filter hit = [3] := by
  rw [block_test]
  decide

theorem list_one : (block 1).filter hit = [5,7,13] := by
  rw [block_test]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem list_two : (block 2).filter hit = [17,19,31,61,89,107,127] := by
  rw [block_test]
  decide +kernel

theorem first_three : ∀ j, j ≤ 2 → count j = target j := by
  intro j hj
  unfold count
  rw [List.countP_eq_length_filter]
  have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hh with rfl | rfl | rfl
  · rw [list_zero]; rfl
  · rw [list_one]; rfl
  · rw [list_two]; rfl

#print axioms residue_eq
#print axioms hit_eq_test
#print axioms block_test
#print axioms list_zero
#print axioms list_one
#print axioms list_two
#print axioms first_three

end Early
