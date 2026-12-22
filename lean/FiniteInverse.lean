import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An inverse with a coordinate bound over an ordered field

A finite-dimensional argument suffices over the rationals. There is
no need to pass to limits in a noncomplete field.
-/

namespace Zhou.Quadrature

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {J : Type} [Fintype J] [Nonempty J]

omit [IsStrictOrderedRing K] in
theorem maximum (f : J → K) : ∃ j, ∀ k, |f k| ≤ |f j| := by
  obtain ⟨j, _, h⟩ := exists_max_image univ (fun k => |f k|) univ_nonempty
  exact ⟨j, fun k => h k (mem_univ _)⟩

theorem bounded_inverse (T : (J → K) →ₗ[K] (J → K)) (r : K) (hr : r < 1)
    (bound : ∀ f M, (∀ j, |f j| ≤ M) → ∀ j, |T f j| ≤ r*M)
    (b : J → K) (ε : K) (hb : ∀ j, |b j| ≤ ε) :
    ∃ f : J → K, (∀ j, f j + T f j = b j) ∧ ∀ j, |f j| ≤ ε / (1-r) := by
  let U : (J → K) →ₗ[K] (J → K) := LinearMap.id + T
  have hinj : Function.Injective U := by
    apply (injective_iff_map_eq_zero U).mpr
    intro f hf
    obtain ⟨j, hj⟩ := maximum f
    have hz : f j + T f j = 0 := congrFun hf j
    have hm : |T f j| ≤ r * |f j| := bound f _ hj j
    have he : |f j| = |T f j| := by rw [eq_neg_of_add_eq_zero_left hz, abs_neg]
    have hh : |f j| = 0 := by
      nlinarith [abs_nonneg (f j)]
    funext i
    exact abs_eq_zero.mp (le_antisymm ((hj i).trans_eq hh) (abs_nonneg _))
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective hinj b
  have he : ∀ j, f j + T f j = b j := fun j => congrFun hf j
  refine ⟨f, he, ?_⟩
  obtain ⟨j, hj⟩ := maximum f
  intro i
  apply (hj i).trans
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  have h : |f j| ≤ |b j| + |T f j| := by
    conv => lhs; rw [eq_sub_of_add_eq (he j)]
    exact abs_sub _ _
  linarith [hb j, bound f _ hj j]

#print axioms bounded_inverse

end Zhou.Quadrature
