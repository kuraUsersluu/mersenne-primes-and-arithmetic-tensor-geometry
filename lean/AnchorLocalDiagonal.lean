import AnchorLocalOrtho

/-!
# Multiplication by a common element of short support

Suppose the intersections Y ∩ Z and X ∩ Y both attain the lower
dimension bound. If e is supported on p and q in all three lists,
multiplication by e acts diagonally on the other columns of X modulo
the span of the two exceptional columns.
-/

namespace BinaryAnchor

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}

namespace LocalData

variable (h : LocalData X Y Z f)

theorem axis_expansion (X : (Fin m → K) →ₗ[K] L) (u : Fin m → K) :
    X u = ∑ i, u i • axis X i := by
  have hu : u = ∑ i, u i • (Pi.single i 1 : Fin m → K) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  simpa only [map_sum, map_smul, axis] using congrArg X hu

include h

theorem supported_pair {a : L} (ha : a ∈ LinearMap.range X) {p q : Fin m}
    (hs : ∀ i, i ≠ p → i ≠ q → coeff X a i = 0) :
    a ∈ span K {axis X p, axis X q} := by
  rw [← h.reconstruct ha, axis_expansion]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hip : i = p
  · subst i
    exact smul_mem _ _ (subset_span (by simp))
  by_cases hiq : i = q
  · subst i
    exact smul_mem _ _ (subset_span (by simp))
  rw [hs i hip hiq, zero_smul]
  exact zero_mem _

private theorem off_diagonal {e : L} {i j : Fin m} (hij : i ≠ j)
    (hx : e * axis X i ∈ LinearMap.range X) (hz : e * axis Z j ∈ LinearMap.range Z) :
    coeff X (e * axis X i) j = 0 := by
  rw [h.coordinate hx j, show e * axis X i * axis Y j * axis Z j =
      axis X i * axis Y j * (e * axis Z j) by ring,
    ← h.cycle.cycle.reconstruct hz, show axis Y j = Y (Pi.single j 1) from rfl,
    h.read_first, Pi.single_eq_of_ne hij, zero_mul]

variable [FiniteDimensional K L] (hm : 6 ≤ m) (hd : finrank K L = 2 * m + 3)

include hm hd

theorem mul_axis_mem (hyz : finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) = m - 2)
    {e : L} (hy : e ∈ LinearMap.range Y) (hz : e ∈ LinearMap.range Z)
    {i : Fin m} (hyi : coeff Y e i = 0) (hzi : coeff Z e i = 0) :
    e * axis X i ∈ LinearMap.range X := by
  refine h.mem_of_minimal hm hd hyz ?_ ?_ ?_
  · obtain ⟨v, rfl⟩ := hy
    rw [mul_comm]
    exact h.xy _ v
  · intro v
    rw [mul_assoc, mul_comm, ← h.cycle.cycle.reconstruct hz, h.read_first, hzi, mul_zero]
  · intro w
    rw [mul_assoc, mul_comm, ← h.swap12.reconstruct hy, h.swap23.read_first, hyi, mul_zero]

theorem diagonal_mod_pair (hyz : finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) = m - 2)
    (hxy : finrank K ↥(LinearMap.range X ⊓ LinearMap.range Y) = m - 2)
    {e : L} (hx : e ∈ LinearMap.range X) (hy : e ∈ LinearMap.range Y)
    (hz : e ∈ LinearMap.range Z) {p q : Fin m}
    (he : ∀ i, i ≠ p → i ≠ q → coeff X e i = 0 ∧ coeff Y e i = 0 ∧ coeff Z e i = 0)
    {i : Fin m} (hip : i ≠ p) (hiq : i ≠ q) :
    ∃ a : K, e * axis X i - a • axis X i ∈ span K {axis X p, axis X q} := by
  have hi := h.mul_axis_mem hm hd hyz hy hz (he i hip hiq).2.1 (he i hip hiq).2.2
  let a := coeff X (e * axis X i) i
  refine ⟨a, h.supported_pair ((LinearMap.range X).sub_mem hi
    ((LinearMap.range X).smul_mem a ⟨_, rfl⟩)) ?_⟩
  intro j hjp hjq
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, h.coeff_apply]
  by_cases hji : j = i
  · subst j
    simp [a]
  have hj := h.cycle.cycle.mul_axis_mem hm hd hxy hx hy
    (he j hjp hjq).1 (he j hjp hjq).2.1
  rw [h.off_diagonal (Ne.symm hji) hi hj, Pi.single_eq_of_ne hji, smul_zero, sub_zero]

#print axioms axis_expansion
#print axioms supported_pair
#print axioms mul_axis_mem
#print axioms diagonal_mod_pair

end LocalData

end BinaryAnchor
