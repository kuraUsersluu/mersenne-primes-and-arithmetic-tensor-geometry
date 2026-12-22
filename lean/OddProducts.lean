import OddMultiplication

/-!
# Products of two different kernel vectors at equality

Expanding in the second list shows that multiplication by xᵢ sends
the kernel to the i-th axis modulo the kernel. The product xᵢ xⱼ
therefore belongs to the kernel if i ≠ j. A third index k forces its
k-th coefficient to vanish as well.
-/

namespace OddMultiplication.Normalized

open Finset Module

section Algebra

variable {K L : Type} [Field K] [CommRing L] [Algebra K L] {n : ℕ}
  (A : Normalized K L n)

theorem x_ne (i : Option (Fin n)) : A.x i ≠ 0 := by
  intro he
  have h := A.diag i i i
  simp [he] at h

theorem independent {i j : Option (Fin n)} (hij : i ≠ j) (c : K) :
    A.x i ≠ c • A.x j := by
  intro he
  have h := A.diag i i i
  rw [he, smul_mul_assoc, map_smul, A.diag] at h
  simp [Ne.symm hij] at h

theorem nonscalar (i : Fin n) (c : K) : A.x i ≠ algebraMap K L c := by
  simpa [A.x₀, Algebra.smul_def] using A.independent (i := some i) (j := none) (by simp) c

variable [FiniteDimensional K L] (hd : finrank K L = 2*n + 1)
include hd

theorem axis (i : Fin n) (k : Option (Fin n)) (hne : some i ≠ k)
    (z : L) (hz : ∀ j, A.D j z = 0) : A.D k (A.x i * z) = 0 := by
  have he := A.swap.kernel hd z hz
  rw [he,mul_sum,map_sum]
  apply sum_eq_zero
  intro j _
  change A.D k (A.x i * (_ • A.y j)) = _
  rw [mul_smul_comm, map_smul, A.diag, if_neg (fun h => hne (h.1.trans h.2)), smul_zero]

theorem off_diagonal {i j : Fin n} (hij : i ≠ j) (k : Option (Fin n)) :
    A.D k (A.x i * A.x j) = 0 := by
  by_cases hi : some i = k
  · rw [mul_comm]
    exact A.axis hd j k (fun e => hij (Option.some.inj (hi.trans e.symm))) _ (A.x_zero i)
  exact A.axis hd i k hi _ (A.x_zero j)

theorem third (i j k : Fin n) (hi : k ≠ i) (hj : k ≠ j) :
    A.D k (A.x i * A.x j * A.y k) = 0 := by
  rw [mul_assoc]
  apply A.axis hd i k (by simp [Ne.symm hi])
  intro m
  rw [A.diag, if_neg (by simp [Ne.symm hj])]

theorem product_units {i j : Fin n} (hi : IsUnit (A.x i)) (hj : IsUnit (A.x j))
    (hij : i ≠ j) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ A.x i * A.x j = a • A.x i + b • A.x j := by
  let c (k : Fin n) := A.D k (A.x i * A.x j * A.y k)
  have he : A.x i * A.x j = c i • A.x i + c j • A.x j := by
    rw [A.kernel hd _ (A.off_diagonal hd hij)]
    calc
      _ = ∑ k ∈ ({i,j} : Finset (Fin n)), c k • A.x k := by
        symm
        apply sum_subset (subset_univ _)
        intro k _ hk
        simp only [mem_insert, mem_singleton, not_or] at hk
        rw [show c k = 0 from A.third hd i j k hk.1 hk.2, zero_smul]
      _ = _ := by rw [sum_insert (by simpa using hij), sum_singleton]
  refine ⟨c i, c j, ?_, ?_, he⟩
  · intro h
    rw [h,zero_smul,zero_add,Algebra.smul_def] at he
    exact A.nonscalar i _ (hj.mul_right_cancel he)
  · intro h
    rw [h,zero_smul,add_zero,Algebra.smul_def,mul_comm (A.x i)] at he
    exact A.nonscalar j _ (hi.mul_right_cancel he)

end Algebra

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  (A : Normalized K L n) [FiniteDimensional K L] (hd : finrank K L = 2*n + 1)

include hd in
theorem product {i j : Fin n} (hij : i ≠ j) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ A.x i * A.x j = a • A.x i + b • A.x j :=
  A.product_units hd (isUnit_iff_ne_zero.mpr (A.x_ne i))
    (isUnit_iff_ne_zero.mpr (A.x_ne j)) hij

#print axioms axis
#print axioms product_units
#print axioms product

end OddMultiplication.Normalized
