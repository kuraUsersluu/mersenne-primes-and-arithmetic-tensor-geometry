import HullVectorRows

/-!
# The smallest possible cubic space

If XU has dimension 2n, it is equal to each xᵢ times the kernel of
the i-th output coordinate on X². A multiplier carrying X into U must
vanish, since it would otherwise contradict the dimension bound for
a pair of translates.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- Products of X with the output kernel on X². -/
abbrev cubicSpace : Submodule K L := LinearMap.range X * productKernel X D

variable [FiniteDimensional K L] (hn : 7 ≤ n)
  (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2 * n + 1)

variable (hb : finrank K (cubicSpace X D) = 2 * n)

include h hd hb

theorem cubic_eq (i : Fin n) :
    cubicSpace X D =
      ((LinearMap.range X * LinearMap.range X) ⊓ LinearMap.ker ((LinearMap.proj i).comp D)).map
        (LinearMap.mulLeft K (column X i)) := by
  symm
  refine Submodule.eq_of_le_of_finrank_le (translated_coordinate_le X D h le_rfl i) ?_
  let f := (LinearMap.proj i).comp D
  have hr := dimension_map_kernel f (LinearMap.range X * LinearMap.range X)
  have hs : finrank K ((LinearMap.range X * LinearMap.range X).map f) ≤ 1 := by
    simpa using Submodule.finrank_le ((LinearMap.range X * LinearMap.range X).map f)
  rw [translate_dim _ (column_ne_zero X D h i)]
  change finrank K (cubicSpace X D) ≤
    finrank K ↥((LinearMap.range X * LinearMap.range X) ⊓ LinearMap.ker f)
  omega

theorem mul_mem_cubic (i : Fin n) (w : L) :
    column X i * w ∈ cubicSpace X D ↔
    w ∈ LinearMap.range X * LinearMap.range X ∧ D w i = 0 := by
  rw [cubic_eq X D h hd hb i]
  constructor
  · rintro ⟨v, hv, he⟩
    have hvw : v = w := mul_left_cancel₀ (column_ne_zero X D h i) he
    subst v
    exact ⟨hv.1, hv.2⟩
  exact fun hw => ⟨w, ⟨hw.1, hw.2⟩, rfl⟩

omit hb in
include hn in
theorem multiplier_zero {t : L}
    (ht : ∀ i, t * column X i ∈ productKernel X D) : t = 0 := by
  by_contra ht0
  let j : Fin n := ⟨0, by omega⟩
  have hj := column_ne_zero X D h j
  have htj : t ≠ column X j := by
    intro he
    have hz : D (t * column X j) = 0 := (ht j).1
    rw [he, column, h] at hz
    have hj' := congrFun hz j
    simp at hj'
  have hl := pair_sum_bound X D h hn ht0 hj htj
  let S := span K {column X j * column X j}
  have hs : finrank K S = 1 := finrank_span_singleton (mul_ne_zero hj hj)
  have hle : (LinearMap.range X).map (LinearMap.mulLeft K t) ⊔
      (LinearMap.range X).map (LinearMap.mulLeft K (column X j)) ≤ productKernel X D ⊔ S := by
    apply sup_le
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      change t * X u ∈ _
      rw [column_expansion X u, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [mul_smul_comm]
      exact smul_mem _ _ (mem_sup_left (ht i))
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      change column X j * X u ∈ _
      rw [column_expansion X u, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [mul_smul_comm]
      apply Submodule.smul_mem
      by_cases hji : j = i
      · subst i
        exact mem_sup_right (mem_span_singleton_self _)
      exact mem_sup_left (mixed_product_mem X D h hji)
  have hlow := hl.trans (finrank_mono hle)
  have hu : finrank K (productKernel X D) = n + 1 := product_kernel_rank X D h hd
  have hsum := finrank_sup_add_finrank_inf_eq (productKernel X D) S
  omega

#print axioms cubic_eq
#print axioms mul_mem_cubic
#print axioms multiplier_zero

end BinaryHull.Plane
