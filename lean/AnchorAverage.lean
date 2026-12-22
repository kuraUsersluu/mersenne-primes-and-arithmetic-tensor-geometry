import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# The mean distance in a constant-weight family

Count common coordinates over ordered pairs, including equal indices.
Cauchy–Schwarz bounds this count from below. A lower bound on distances
between distinct indices gives an upper bound on the same count.
-/

namespace BinaryAnchor

open Finset

variable {I : Type} [Fintype I] {m c k : ℕ}

private theorem common_coordinates (A : I → Finset (Fin m)) (hw : ∀ i, (A i).card = k) :
    (Fintype.card I * k)^2 ≤ m * ∑ i, ∑ j, (A i ∩ A j).card := by
  let b (x : Fin m) (i : I) : ℕ := if x ∈ A i then 1 else 0
  have hrow (i : I) : ∑ x, b x i = k := by
    simp [b, hw]
  have hpair (i j : I) : ∑ x, b x i * b x j = (A i ∩ A j).card := by
    calc
      _ = ∑ x : Fin m, if x ∈ A i ∩ A j then 1 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hi : x ∈ A i <;> simp [b, hi]
      _ = _ := by rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  have hcount : ∑ x, (∑ i, b x i)^2 = ∑ i, ∑ j, (A i ∩ A j).card := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [hpair]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => 1 : Fin m → ℕ)
    (fun x => ∑ i, b x i)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hcount] at h
  rw [sum_comm, show ∑ i, ∑ x, b x i = Fintype.card I * k by simp [hrow]] at h
  exact h

/-- A finite bound on the size of a family of words of weight k.
The symmetric difference of two supports is their Hamming distance. -/
theorem average_bound [Nonempty I] (A : I → Finset (Fin m)) (hw : ∀ i, (A i).card = k)
    (h : ∀ i j, i ≠ j →
      m+1 ≤ 2*((A i \ A j).card + (A j \ A i).card)+2*c) :
    m*(m+1)*Fintype.card I ≤
      2*c*m*Fintype.card I + 4*k*(m-k)*Fintype.card I + m*(m+1) := by
  classical
  let M := Fintype.card I
  have hk : k ≤ m := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa only [hw, Fintype.card_fin] using (A i).card_le_univ
  have hpair (i j : I) : m+1 + 4*(A i ∩ A j).card ≤
      (4*k+2*c) + (if i = j then m+1 else 0) := by
    by_cases he : i = j
    · subst j
      rw [inter_self, hw, if_pos rfl]
      omega
    rw [if_neg he]
    have h₁ := card_sdiff_add_card_inter (A i) (A j)
    have h₂ := card_sdiff_add_card_inter (A j) (A i)
    rw [hw] at h₁
    rw [hw, inter_comm] at h₂
    have := h i j he
    omega
  have hsum := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpair i j
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Fintype.sum_ite_eq, Nat.cast_id, ← mul_add] at hsum
  change M * (M*(m+1)) + 4*(∑ i, ∑ j, (A i ∩ A j).card) ≤
    M * (M*(4*k+2*c) + (m+1)) at hsum
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M from Fintype.card_pos)
  apply Nat.le_of_add_le_add_right (b := 4*(M*k)^2)
  change m*(m+1)*M*M + 4*(M*k)^2 ≤
    (2*c*m*M + 4*k*(m-k)*M + m*(m+1))*M + 4*(M*k)^2
  calc
    _ ≤ m*(m+1)*M*M + 4*(m * ∑ i, ∑ j, (A i ∩ A j).card) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 4 (common_coordinates A hw)) _
    _ = m * (M * (M*(m+1)) + 4*(∑ i, ∑ j, (A i ∩ A j).card)) := by ring
    _ ≤ m * (M * (M*(4*k+2*c) + (m+1))) := Nat.mul_le_mul_left m hsum
    _ = (2*c*m*M + 4*k*((m-k)+k)*M + m*(m+1))*M := by
      rw [Nat.sub_add_cancel hk]
      ring
    _ = _ := by ring

#print axioms average_bound

end BinaryAnchor
