import HullVectorRows

/-!
# Linear functionals on the span of cubic products

In a binary square span of dimension 2n+1 fix one column xᵢ.
If XU has dimension greater than 2n, a functional on XU that kills
xᵢ times the kernel of the i-th coordinate can be chosen nonzero.
Its values on xᵣU depend only on the projection of U along row i.
-/

namespace BinaryHull

open Module Submodule ProductSpaces Plane

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- The required vanishing on the multiples of a coordinate hyperplane. -/
def Vanishes (i : Fin n) (f : L →ₗ[K] K) : Prop :=
  ∀ a ∈ LinearMap.range X * LinearMap.range X, D a i = 0 → f (column X i * a) = 0

include h

theorem choose_cubic_form [FiniteDimensional K L]
    (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2*n+1)
    (hb : 2*n < finrank K (LinearMap.range X * productKernel X D)) (i : Fin n) :
    ∃ f : L →ₗ[K] K, Vanishes X D i f ∧
      ∃ l, l ≠ i ∧ ∃ u ∈ productKernel X D, f (column X l * u) ≠ 0 := by
  let A := LinearMap.range X * LinearMap.range X
  let T := A ⊓ LinearMap.ker ((LinearMap.proj i).comp D)
  let S := T.map (LinearMap.mulLeft K (column X i))
  have ht : T < A := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro he
    have hu := he (show column X i * X 1 ∈ A from mul_mem_mul ⟨_,rfl⟩ ⟨_,rfl⟩)
    have hz : D (column X i * X 1) i = 0 := hu.2
    rw [column_output X D h] at hz
    simp at hz
  have hs : finrank K S ≤ 2*n := by
    have ha : finrank K A = 2*n+1 := hd
    have hi := finrank_lt_finrank_of_lt ht
    unfold S
    rw [translate_dim _ (column_ne_zero X D h i)]
    omega
  have hn : ¬ LinearMap.range X * productKernel X D ≤ S :=
    fun hf => (not_le.mpr hb) ((finrank_mono hf).trans hs)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  obtain ⟨f,hf,hf'⟩ := exists_dual_map_eq_bot_of_notMem hx' inferInstance
  have hz : Vanishes X D i f := by
    intro a ha h₀
    have h1 : f (column X i * a) ∈ S.map f := ⟨_,⟨a,⟨ha,h₀⟩,rfl⟩,rfl⟩
    rwa [hf', mem_bot] at h1
  refine ⟨f,hz,?_⟩
  by_contra! he
  have hle : LinearMap.range X * productKernel X D ≤ LinearMap.ker f := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨v,rfl⟩ u hu
    change f (X v * u) = 0
    rw [column_expansion X v,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [smul_mul_assoc,map_smul]
    by_cases hl : l = i
    · rw [hl,hz u hu.2 (congrFun (show D u = 0 from hu.1) i), smul_zero]
    rw [he l hl u hu, smul_zero]
  exact hf (hle hx)

omit h in
theorem Vanishes.row (i : Fin n) (f : L →ₗ[K] K) (hf : Vanishes X D i f)
    (r : Fin n) (u : L) (hu : u ∈ rowSpace X D i)
    (h : ∀ a b, D (X a * X b) = a * b) : f (column X r * u) = 0 := by
  obtain ⟨⟨_,⟨a,rfl⟩,rfl⟩,ha⟩ := hu
  have he : D (column X i * X a) = 0 := ha
  rw [column_output X D h] at he
  have hz : a i = 0 := by simpa using congrFun he i
  change f (column X r * (column X i * X a)) = 0
  rw [mul_left_comm]
  apply hf _ (mul_mem_mul ⟨_,rfl⟩ ⟨_,rfl⟩)
  change D (X (Pi.single r 1) * X a) i = 0
  rw [h,Pi.mul_apply,hz,mul_zero]

theorem cut_evaluation {i : Fin n} {f : L →ₗ[K] K} (hf : Vanishes X D i f)
    (r : Fin n) (u : L) :
    f (column X r * cut (rowSpace X D i) u) = f (column X r * u) := by
  have he := Vanishes.row X D i f hf r _ (sub_cut_mem (rowSpace X D i) u) h
  rw [mul_sub,map_sub,sub_eq_zero] at he
  exact he.symm

omit h in
theorem row_annihilation (i : Fin n) (f : L →ₗ[K] K)
    (hf : ∀ j, j ≠ i → f (column X i * column X j) = 0)
    (u : Fin n → K) (hu : u i = 0) : f (column X i * X u) = 0 := by
  rw [column_expansion X u,Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = i
  · rw [hj,hu,zero_smul,mul_zero,map_zero]
  rw [mul_smul_comm,map_smul,hf j hj,smul_zero]

theorem two_rows [FiniteDimensional K L] (hn : 7 ≤ n)
    (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2*n+1)
    (i j : Fin n) (hij : i ≠ j) (f : L →ₗ[K] K)
    (hi : ∀ k, k ≠ i → f (column X i * column X k) = 0)
    (hj : ∀ k, k ≠ j → f (column X j * column X k) = 0) :
    ∀ u ∈ productKernel X D, f u = 0 := by
  intro u hu
  obtain ⟨a,b,ha,hb,rfl⟩ := product_kernel_expression X D h hn hd hij hu
  rw [map_add,row_annihilation X i f hi a ha,row_annihilation X j f hj b hb,zero_add]

#print axioms choose_cubic_form
#print axioms Vanishes.row
#print axioms cut_evaluation
#print axioms row_annihilation
#print axioms two_rows

end BinaryHull
