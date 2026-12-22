import HullShift
import ProductProjection

/-!
# Products with a subspace of the binary input space

On reducing the dimension of a subspace T by one, choose a coordinate
which is nonzero on T, then intersect with its kernel. The corresponding
output vanishes on all products from the smaller subspace. Thus the
product dimension grows by at least one at each step above dimension two.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
  (X : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
  (h : ∀ u v, D (X u * X v) = u * v)

include h

theorem two_generators (T : Submodule (ZMod 2) L) (ht : 2 ≤ finrank (ZMod 2) T) :
    4 * n ≤ 3 * finrank (ZMod 2) (T * LinearMap.range X) := by
  have h₀ : T ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at ht
    omega
  obtain ⟨a,ha,h₁⟩ := exists_mem_ne_zero_of_ne_bot h₀
  have h₂ : ¬ T ≤ span (ZMod 2) {a} := by
    intro he
    have := finrank_mono he
    rw [finrank_span_singleton h₁] at this
    omega
  obtain ⟨b,hb,h₃⟩ := Set.not_subset.mp h₂
  have h₄ : b ≠ 0 := fun he => h₃ (he.symm ▸ zero_mem _)
  have h₅ : a ≠ b := fun he => h₃ (he ▸ subset_span (Set.mem_singleton a))
  apply (pair_sum_growth X D h h₁ h₄ h₅).trans
  apply Nat.mul_le_mul_left
  apply finrank_mono
  refine sup_le ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact mul_mem_mul ha hx
  · rintro _ ⟨x,hx,rfl⟩
    exact mul_mem_mul hb hx

theorem coordinate_cut (T : Submodule (ZMod 2) L) (ht : T ≤ LinearMap.range X)
    (hn : T ≠ ⊥) :
    ∃ T' : Submodule (ZMod 2) L, T' ≤ T ∧
      finrank (ZMod 2) T' + 1 = finrank (ZMod 2) T ∧
      T' * LinearMap.range X < T * LinearMap.range X := by
  obtain ⟨a,ha,h₀⟩ := exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨u,rfl⟩ := ht ha
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! he
    have hu : u = 0 := funext he
    exact h₀ (by rw [hu,map_zero])
  let f := (LinearMap.proj i).comp D
  let p := f.comp (LinearMap.mulRight (ZMod 2) (X 1))
  have hp (v : Fin n → ZMod 2) : p (X v) = v i := by
    change D (X v * X 1) i = v i
    rw [h,mul_one]
  let T' := T ⊓ LinearMap.ker p
  have hle : T' ≤ T := inf_le_left
  have he : T' < T := lt_of_le_not_ge hle fun h' => hi ((hp u).symm.trans (h' ha).2)
  have hd := dimension_map_kernel p T
  have hd' := (T.map p).finrank_le
  rw [finrank_self] at hd'
  have hlt := finrank_lt_finrank_of_lt he
  change finrank (ZMod 2) (T.map p) + finrank (ZMod 2) T' = _ at hd
  refine ⟨T',hle,by omega, ?_⟩
  have hz : T' * LinearMap.range X ≤ LinearMap.ker f := by
    apply Submodule.mul_le.mpr
    rintro a ha' _ ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := ht ha'.1
    have hv : v i = 0 := (hp v).symm.trans ha'.2
    change D (X v * X w) i = 0
    rw [h,Pi.mul_apply,hv,zero_mul]
  refine lt_of_le_not_ge (Submodule.mul_le.mpr fun _ h₁ _ h₂ =>
    mul_mem_mul (hle h₁) h₂) ?_
  intro hy
  have hk := hz (hy (mul_mem_mul ha (LinearMap.mem_range_self X 1)))
  exact hi ((hp u).symm.trans hk)

theorem product_growth (T : Submodule (ZMod 2) L) (ht : T ≤ LinearMap.range X)
    (hd : 2 ≤ finrank (ZMod 2) T) :
    3 * finrank (ZMod 2) T + 4*n ≤ 3 * finrank (ZMod 2) (T * LinearMap.range X) + 6 := by
  generalize hn : finrank (ZMod 2) T = r at *
  induction r generalizing T with
  | zero => omega
  | succ r ih =>
    by_cases h₂ : r = 1
    · subst r
      have := two_generators X D h T (by omega)
      omega
    have h₀ : T ≠ ⊥ := by
      intro he
      rw [he,finrank_bot] at hn
      omega
    obtain ⟨T',hle,hr,hl⟩ := coordinate_cut X D h T ht h₀
    have h₁ := ih T' (hle.trans ht) (by omega) (by omega)
    have := finrank_lt_finrank_of_lt hl
    omega

theorem square_growth (hn : 2 ≤ n) :
    7 * n ≤ 3 * finrank (ZMod 2) (LinearMap.range X * LinearMap.range X) + 6 := by
  have hr := input_rank X D h
  have := product_growth X D h (LinearMap.range X) le_rfl (by omega)
  omega

theorem product_bound (hn : 7 ≤ n) :
    2*n+1 ≤ finrank (ZMod 2) (LinearMap.range X * LinearMap.range X) := by
  have := square_growth X D h (by omega)
  omega

theorem degree_bound (hn : 7 ≤ n) : 2*n+1 ≤ finrank (ZMod 2) L :=
  (product_bound X D h hn).trans (finrank_le _)

theorem product_full (hn : 7 ≤ n) (hd : finrank (ZMod 2) L = 2*n+1) :
    LinearMap.range X * LinearMap.range X = ⊤ := by
  have hr := input_rank X D h
  have h₁ := product_growth X D h (LinearMap.range X) le_rfl (by omega)
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top]
  omega

#print axioms two_generators
#print axioms coordinate_cut
#print axioms product_growth
#print axioms square_growth
#print axioms product_bound
#print axioms degree_bound
#print axioms product_full

end BinaryHull
