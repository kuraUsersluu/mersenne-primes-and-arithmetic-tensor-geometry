import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-!
# Comparing coefficients after projection to a field

The family consists of 1, T and the selected columns. Extending its
coordinate maps to the whole field lets us compare coefficients without
assuming that these vectors span the extension.
-/

namespace ProjectedCubic

open Finset

variable {K L I : Type} [Field K] [Field L] [Algebra K L] {T : L} {u : I → L}

/-- The two additional indices are the unit and the common remainder. -/
def family (T : L) (u : I → L) : Option (Option I) → L :=
  fun p => p.elim 1 (fun q => q.elim T u)

theorem coordinate {J : Type} {v : J → L} (hi : LinearIndependent K v) (i : J) :
    ∃ d : L →ₗ[K] K, d (v i) = 1 ∧ ∀ j, i ≠ j → d (v j) = 0 := by
  classical
  let f := Finsupp.linearCombination K v
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hi
  let d : L →ₗ[K] K := (Finsupp.lapply i).comp f.leftInverse
  have hd (j : J) : d (v j) = (Finsupp.single j (1 : K)) i := by
    have hj : f (Finsupp.single j (1 : K)) = v j := by
      simp [f, Finsupp.linearCombination_single]
    unfold d
    rw [← hj, LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj hf,
      Finsupp.lapply_apply]
  refine ⟨d, by rw [hd, Finsupp.single_eq_same], ?_⟩
  intro j hij
  rw [hd, Finsupp.single_eq_of_ne hij]

theorem read_T (hi : LinearIndependent K (family T u)) :
    ∃ d : L →ₗ[K] K, d T = 1 ∧ d 1 = 0 ∧ ∀ i, d (u i) = 0 := by
  obtain ⟨d, ht, hd⟩ := coordinate hi (some none)
  exact ⟨d, ht, hd none (by simp), fun i => hd (some (some i)) (by simp)⟩

theorem read_columns (hi : LinearIndependent K (family T u)) :
    ∃ d : I → L →ₗ[K] K, (∀ i, d i (u i) = 1) ∧ (∀ i, d i T = 0) ∧
      (∀ i, d i 1 = 0) ∧ ∀ i j, i ≠ j → d i (u j) = 0 := by
  choose d hd he using fun i => coordinate hi (some (some i))
  exact ⟨d, hd, fun i => he i (some none) (by simp), fun i => he i none (by simp),
    fun i j hij => he i (some (some j)) (by simp [hij])⟩

theorem nonscalar (hi : LinearIndependent K (family T u)) (a : K) :
    T - algebraMap K L a ≠ 0 := by
  obtain ⟨d, ht, h1, _⟩ := read_T hi
  intro h
  have he := congrArg d (sub_eq_zero.mp h)
  rw [ht, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero] at he
  exact one_ne_zero he

theorem distinct_mod_scalars (hi : LinearIndependent K (family T u)) {i j : I}
    (a : K) (h : u i - u j = algebraMap K L a) : i = j := by
  by_contra hij
  obtain ⟨d, hu, _, h1, hd⟩ := read_columns hi
  have he := congrArg (d i) h
  rw [map_sub, hu, hd i j hij, sub_zero, Algebra.algebraMap_eq_smul_one,
    map_smul, h1, smul_zero] at he
  exact one_ne_zero he

variable [Fintype I]

theorem third (hn : 3 ≤ Fintype.card I) (i k : I) : ∃ j, i ≠ j ∧ j ≠ k := by
  classical
  have h : ({i, k} : Finset I).card < (univ : Finset I).card := by
    have he := card_insert_le i ({k} : Finset I)
    rw [card_singleton] at he
    rw [card_univ]
    omega
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert, mem_singleton, not_or] at hj
  exact ⟨j, Ne.symm hj.1, hj.2⟩

/-- A symmetric function of two distinct indices is constant if it has
the same value on two sides of each triangle. -/
theorem edge_constant {B : Type} (hn : 3 ≤ Fintype.card I) (f : I → I → B)
    (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → f i j = f j k) :
    ∃ c : B, ∀ i j, i ≠ j → f i j = c := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨b, hab, _⟩ := third hn a a
  have h (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) : f i j = f j k := by
    by_cases he : i = k
    · subst k
      exact hs i j
    exact ht i j k hij hjk he
  refine ⟨f a b, fun i j hij => ?_⟩
  by_cases he : j = a
  · subst j
    exact h i a b hij hab
  exact (h i j a hij he).trans (h j a b he hab)

#print axioms coordinate
#print axioms read_T
#print axioms read_columns
#print axioms nonscalar
#print axioms distinct_mod_scalars
#print axioms third
#print axioms edge_constant

end ProjectedCubic
