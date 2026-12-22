import BinaryDimensions
import OddMultiplication

/-!
# Normalization of three independent lists

Use the distinguished output itself for the functional, after
normalizing the two input lists. Every output coordinate has a unique
representative for the associated nondegenerate pairing.
-/

namespace BinarySubrank

open Module OddMultiplication

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem normalized_lists {n : ℕ} (h : Attains K L n) :
    ∃ (φ : L →ₗ[K] K) (x y z : Fin n → L), Lists φ x y z := by
  obtain ⟨A⟩ := normalize h
  let φ := A.D none
  have hone : φ 1 = 1 := by simpa [A.x₀,A.y₀] using A.diag none none none
  have hs := (duality φ hone).surjective
  choose z hz using (fun i : Fin n => hs (A.D (some i)))
  have he (u : L) (i : Fin n) : φ (u * z i) = A.D (some i) u := by
    rw [mul_comm]
    exact DFunLike.congr_fun (hz i) u
  refine ⟨φ,fun i => A.x i,fun i => A.y i,z,hone,fun i => A.x_zero i none,
    fun i => A.swap.x_zero i none,?_,?_,?_,?_,?_⟩
  · intro i
    have hv := he 1 i
    rw [one_mul] at hv
    rw [hv]
    simpa [A.x₀,A.y₀] using A.diag none none (some i)
  · intro i j
    simpa using A.diag (some i) (some j) none
  · intro i j
    rw [he,A.x_zero]
  · intro i j
    rw [he]
    exact A.swap.x_zero i _
  · intro i j k
    rw [he,A.diag]
    simp

#print axioms normalized_lists

end BinarySubrank
