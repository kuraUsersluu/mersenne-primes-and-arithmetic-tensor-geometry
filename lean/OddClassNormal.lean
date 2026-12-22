import OddEquality

/-!
# The two normalized lists in odd dimension

At equality, the affine entries of the second list are nonzero scalar
multiples of the corresponding entries of the first. If the first list
consists of units, the reciprocal relations supply one generator for the
whole algebra, including when it has nilpotents.
-/

namespace OddMultiplication.Normalized

open Finset Module

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  [FiniteDimensional K R] {n : ℕ}
  (A : Normalized K R n) (hd : finrank K R = 2 * n + 1)

include hd

/-- The coefficient at j in the expansion of yᵢ is Dⱼ(yᵢ yⱼ).
Every term with j ≠ i vanishes. -/
theorem proportional (i : Fin n) :
    ∃ c : K, c ≠ 0 ∧ A.y i = c • A.x i := by
  have h := A.kernel hd (A.y i) (A.swap.x_zero i)
  rw [sum_eq_single_of_mem i (mem_univ i)] at h
  · refine ⟨_, ?_, h⟩
    intro he
    rw [he, zero_smul] at h
    exact A.swap.x_ne i h
  · intro j _ hji
    have he : A.D j (A.y i * A.y j) = 0 := A.swap.off_diagonal hd hji.symm j
    rw [he, zero_smul]

/-- Once the two normalized lists are fixed, the output map is unique. -/
theorem output_unique {E : Option (Fin n) → R →ₗ[K] K}
    (h : ∀ i j k, E k (A.x i * A.y j) = if i = j ∧ j = k then 1 else 0) :
    E = A.D := by
  funext k
  ext z
  obtain ⟨u,v,he,_⟩ := A.expansion hd z
  have hx (i : Fin n) : E k (A.x i) = 0 := by
    simpa [A.y₀] using h i none k
  rw [he, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  simp only [map_smul, hx, A.x_zero, h, A.diag]

/-- Any subalgebra containing the affine entries of the first list
contains a spanning set of the ambient algebra. -/
theorem generates_algebra (B : Subalgebra K R) (hx : ∀ i : Fin n, A.x i ∈ B) :
    B = ⊤ := by
  have hx' (i : Option (Fin n)) : A.x i ∈ B := by
    cases i with
    | none => rw [A.x₀]; exact B.one_mem
    | some i => exact hx i
  have hy (i : Option (Fin n)) : A.y i ∈ B := by
    cases i with
    | none => rw [A.y₀]; exact B.one_mem
    | some i =>
      obtain ⟨c,_,h⟩ := A.proportional hd i
      rw [h]
      exact B.smul_mem (hx i) c
  apply top_unique
  intro z _
  obtain ⟨u,v,he,_⟩ := A.expansion hd z
  rw [he]
  exact B.add_mem (B.sum_mem fun i _ => B.smul_mem (B.mul_mem (hx' i) (hy i)) (u i))
    (B.sum_mem fun i _ => B.smul_mem (hx i) (v i))

omit hd in
private theorem mem_of_mul_mem (B : Subalgebra K R) {x y : R}
    (hy : IsUnit y) (hB : y ∈ B) (hxy : x * y ∈ B) : x ∈ B := by
  have hs : Set.SurjOn (LinearMap.mul K R y) B.toSubmodule B.toSubmodule :=
    (LinearMap.injOn_iff_surjOn (p := B.toSubmodule)
      (f := LinearMap.mul K R y) fun _ hz => B.mul_mem hB hz).mp
      (fun _ _ _ _ he => hy.mul_left_cancel he)
  rw [mul_comm] at hxy
  obtain ⟨z,hz,he⟩ := hs hxy
  exact hy.mul_left_cancel (show y * z = y * x from he) ▸ hz

/-- The same generator works in all factors simultaneously. Every shifted
generator at an affine node is a unit, and its reciprocal is a nonzero
scalar multiple of the corresponding normalized input. -/
theorem unit_parameters (hx : ∀ i : Fin n, IsUnit (A.x i)) :
    ∃ (θ : R) (ξ : Fin n ↪ K) (c : Fin n → K),
      Algebra.adjoin K ({θ} : Set R) = ⊤ ∧
      ∀ i : Fin n, IsUnit (θ - algebraMap K R (ξ i)) ∧ c i ≠ 0 ∧
        A.x i * (θ - algebraMap K R (ξ i)) = algebraMap K R (c i) := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨0,⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,0,
      A.generates_algebra hd _ (fun i => isEmptyElim i),fun i => isEmptyElim i⟩
  let j := Classical.choice h
  obtain ⟨θ,hθ⟩ := (hx j).exists_right_inv
  obtain ⟨ξ,c,hc,he⟩ := A.directions_units hd hx j hθ
  have hu (i : Fin n) : IsUnit (θ - algebraMap K R (ξ i)) := by
    apply isUnit_of_mul_isUnit_right (x := A.x i)
    rw [he]
    exact (isUnit_iff_ne_zero.mpr (hc i)).map (algebraMap K R)
  let B := Algebra.adjoin K ({θ} : Set R)
  refine ⟨θ,ξ,c,A.generates_algebra hd B ?_,fun i => ⟨hu i,hc i,he i⟩⟩
  intro i
  apply mem_of_mul_mem B (hu i)
  · exact B.sub_mem (Algebra.self_mem_adjoin_singleton K θ) (B.algebraMap_mem _)
  · rw [he]
    exact B.algebraMap_mem _

#print axioms proportional
#print axioms output_unique
#print axioms generates_algebra
#print axioms unit_parameters

end OddMultiplication.Normalized
