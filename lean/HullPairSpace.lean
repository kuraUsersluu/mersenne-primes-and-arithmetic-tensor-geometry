import HullShift
import ProductProjection

/-!
# Two column multiples in degree 2n + 1

The output of the sum of two column multiples is exactly the plane of
the two corresponding coordinates. The lower bound n + 3
therefore forces the whole kernel of dimension n + 1 into that sum.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
  (X : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- The image of the i-th standard basis vector. -/
def column (i : Fin n) : L := X (Pi.single i 1)

/-- The sum of the two translates of the input space. -/
def pairSpace (i j : Fin n) : Submodule (ZMod 2) L :=
  (LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) (column X i)) ⊔
    (LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) (column X j))

theorem mem_pairSpace {i j : Fin n} {a : L} :
    a ∈ pairSpace X i j ↔
    ∃ u v, column X i * X u + column X j * X v = a := by
  constructor
  · intro ha
    obtain ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, _, ⟨_, ⟨v, rfl⟩, rfl⟩, he⟩ := mem_sup.mp ha
    exact ⟨u, v, he⟩
  rintro ⟨u, v, rfl⟩
  exact mem_sup.mpr ⟨_, ⟨X u, ⟨u, rfl⟩, rfl⟩, _, ⟨X v, ⟨v, rfl⟩, rfl⟩, rfl⟩

theorem column_expansion (u : Fin n → ZMod 2) :
    X u = ∑ k, u k • column X k := by
  have hu : u = ∑ k, u k • (Pi.single k 1 : Fin n → ZMod 2) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  have he := congrArg X hu
  simpa only [map_sum, map_smul, column] using he

include h

theorem column_output (i : Fin n) (v : Fin n → ZMod 2) :
    D (column X i * X v) = v i • (Pi.single i 1 : Fin n → ZMod 2) := by
  rw [column, h]
  funext k
  by_cases he : k = i
  · subst k
    simp
  simp [Pi.single_eq_of_ne he]

theorem column_ne_zero (i : Fin n) : column X i ≠ 0 := by
  intro he
  have hv := column_output X D h i 1
  rw [he, zero_mul, map_zero] at hv
  have hw := congrFun hv i
  simp at hw

theorem column_ne {i j : Fin n} (hij : i ≠ j) : column X i ≠ column X j := by
  intro he
  have hv := column_output X D h i 1
  rw [he, column_output X D h] at hv
  have hw := congrFun hv i
  simp [Pi.single_eq_of_ne hij] at hw

theorem pair_output (i j : Fin n) :
    (pairSpace X i j).map D = span (ZMod 2) {Pi.single i 1, Pi.single j 1} := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, v, rfl⟩ := (mem_pairSpace X).mp ha
    rw [map_add, column_output X D h, column_output X D h]
    exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
  apply span_le.mpr
  rintro _ (rfl | rfl)
  · refine ⟨column X i * X 1, (mem_pairSpace X).mpr ⟨1, 0, by simp⟩, ?_⟩
    rw [column_output X D h, Pi.one_apply, one_smul]
  refine ⟨column X j * X 1, (mem_pairSpace X).mpr ⟨0, 1, by simp⟩, ?_⟩
  rw [column_output X D h, Pi.one_apply, one_smul]

theorem decoder_onto : Function.Surjective D := by
  intro v
  exact ⟨X v * X 1, by rw [h, mul_one]⟩

variable [FiniteDimensional (ZMod 2) L]

theorem pair_lower (hn : 7 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    n + 3 ≤ finrank (ZMod 2) (pairSpace X i j) :=
  pair_sum_bound X D h hn (column_ne_zero X D h i) (column_ne_zero X D h j)
    (column_ne X D h hij)

omit h [FiniteDimensional (ZMod 2) L] in
theorem pair_le_product (i j : Fin n) :
    pairSpace X i j ≤ LinearMap.range X * LinearMap.range X := by
  intro a ha
  obtain ⟨u, v, rfl⟩ := (mem_pairSpace X).mp ha
  exact add_mem (mul_mem_mul ⟨_, rfl⟩ ⟨u, rfl⟩) (mul_mem_mul ⟨_, rfl⟩ ⟨v, rfl⟩)

variable (hn : 7 ≤ n) {M : Submodule (ZMod 2) L}
  (hm : LinearMap.range X * LinearMap.range X ≤ M) (hd : finrank (ZMod 2) M = 2 * n + 1)

include hm hd

theorem kernel_rank_in :
    finrank (ZMod 2) ↥(LinearMap.ker D ⊓ M) = n + 1 := by
  have hr := dimension_map_kernel D M
  have he : M.map D = ⊤ := by
    apply top_unique
    intro v _
    exact ⟨X v * X 1, hm (mul_mem_mul ⟨v, rfl⟩ ⟨1, rfl⟩), by rw [h, mul_one]⟩
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin, hd, inf_comm] at hr
  omega

include hn

theorem pair_exact_in {i j : Fin n} (hij : i ≠ j) :
    finrank (ZMod 2) (pairSpace X i j) = n + 3 ∧ LinearMap.ker D ⊓ M ≤ pairSpace X i j := by
  have hl := pair_lower X D h hn hij
  have he := dimension_map_kernel D (pairSpace X i j)
  have ho : finrank (ZMod 2) ((pairSpace X i j).map D) ≤ 2 := by
    classical
    rw [pair_output X D h]
    let p : Fin n → ZMod 2 := Pi.single i 1
    let q : Fin n → ZMod 2 := Pi.single j 1
    have ht := finrank_span_finset_le_card (R := ZMod 2) ({p, q} : Finset (Fin n → ZMod 2))
    have heq : p ≠ q := fun h' => column_ne X D h hij (congrArg X h')
    have hc : (({p, q} : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) = {p, q} := by
      ext z
      simp
    rw [Set.finrank, hc, Finset.card_pair heq] at ht
    exact ht
  have hk := kernel_rank_in X D h hm hd
  have hle : pairSpace X i j ⊓ LinearMap.ker D ≤ LinearMap.ker D ⊓ M :=
    le_inf inf_le_right (inf_le_left.trans ((pair_le_product X i j).trans hm))
  have hdim := finrank_mono hle
  refine ⟨by omega, ?_⟩
  rw [← Submodule.eq_of_le_of_finrank_eq hle (by omega)]
  exact inf_le_left

theorem kernel_expression_in {i j : Fin n} (hij : i ≠ j) {a : L}
    (ha : a ∈ LinearMap.ker D ⊓ M) :
    ∃ u v, u i = 0 ∧ v j = 0 ∧ a = column X i * X u + column X j * X v := by
  obtain ⟨u, v, rfl⟩ := (mem_pairSpace X).mp ((pair_exact_in X D h hn hm hd hij).2 ha)
  have hz : D (column X i * X u + column X j * X v) = 0 := ha.1
  rw [map_add, column_output X D h, column_output X D h] at hz
  exact ⟨u, v, by simpa [Pi.single_eq_of_ne hij] using congrFun hz i,
    by simpa [Pi.single_eq_of_ne hij.symm] using congrFun hz j, rfl⟩

#print axioms column_expansion
#print axioms mem_pairSpace
#print axioms column_output
#print axioms column_ne_zero
#print axioms column_ne
#print axioms pair_output
#print axioms decoder_onto
#print axioms pair_lower
#print axioms pair_le_product
#print axioms kernel_rank_in
#print axioms pair_exact_in
#print axioms kernel_expression_in

end BinaryHull
