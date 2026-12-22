import AnchorOverlap
import AnchorThreeBasic

/-!
# A pair with two different column ratios

After scaling the first list so that most columns agree, the remaining
columns differ by the same factor. Their number is at most three. The
sum of the rescaled spans bounds the growth on the other coordinates.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}

theorem range_columns (X : (Fin n → K) →ₗ[K] L) {S : Submodule K L}
    (h : ∀ i, column X i ∈ S) : LinearMap.range X ≤ S := by
  rintro _ ⟨u,rfl⟩
  rw [column_expansion]
  exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (h i)

theorem equal_of_columns (X Y : (Fin n → K) →ₗ[K] L)
    (h : ∀ i, column X i = column Y i) : X = Y := by
  apply LinearMap.ext
  intro u
  rw [column_expansion,column_expansion Y]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

namespace Triple

variable (h : Triple X Y Z f)
include h

theorem equal_of_range (he : LinearMap.range X = LinearMap.range Y) : X = Y := by
  have hv (u) : u ∈ overlap X Y := by
    change X u ∈ LinearMap.range Y
    rw [← he]
    exact LinearMap.mem_range_self _ _
  apply equal_of_columns
  intro i
  let e : Fin n → K := Pi.single i 1
  have hi := h.transfer_cross e (hv _) 1 (hv _)
  rw [mul_one] at hi
  have hi' : transfer X Y e = e := by
    have hi₀ : transfer X Y e ≠ 0 := by
      intro hz
      apply h.nonzero i
      change X e = 0
      rw [h.transfer_spec e (hv _),hz,map_zero]
    have hi₁ : transfer X Y 1 i ≠ 0 := by
      intro hz
      apply hi₀
      rw [hi]
      funext k
      by_cases hk : k = i
      · subst k
        simp [hz]
      simp [e,Pi.single_eq_of_ne hk]
    have hi₂ := (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hi₁
    rw [hi]
    funext k
    by_cases hk : k = i
    · subst k
      simp [hi₂]
    simp [e,Pi.single_eq_of_ne hk]
  exact (h.transfer_spec _ (hv e)).trans (congrArg Y hi')

variable [FiniteDimensional K L]

theorem exception_count {s : Finset (Fin n)} {t : L} (ht : t ≠ 0) (ht1 : t ≠ 1)
    (h_in : ∀ i ∈ s, t * column X i = column Y i)
    (hw : width X Y ≤ n+1) : s.card ≤ 3 := by
  have hr := h.agreement hw
  have hd := (X-Y).finrank_range_add_finrank_ker
  rw [coordinate_rank] at hd
  have hle : (columnsOn Y s).map (LinearMap.mulLeft K (t⁻¹-1)) ≤ LinearMap.range (X-Y) := by
    rw [columnsOn,Submodule.map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change column X i - column Y i = (t⁻¹-1) * column Y i
    rw [sub_mul,one_mul,← h_in i hi, inv_mul_cancel_left₀ ht]
  have hi := finrank_mono hle
  rw [ProductSpaces.translate_dim _ (sub_ne_zero.mpr (inv_ne_one.mpr ht1)),
    columnsOn_rank _ _ h.swap.injective] at hi
  omega

theorem remaining_growth {s : Finset (Fin n)} {t : L} (hs : s.card = 3)
    (h_in : ∀ i ∈ s, t * column X i = column Y i)
    (h_out : ∀ i ∉ s, column X i = column Y i)
    (hw : n+1 < width (scale t X) Y) :
    n-1 ≤ finrank K ↥(columnsOn Y sᶜ ⊔ (columnsOn Y sᶜ).map (LinearMap.mulLeft K t)) := by
  let A := columnsOn Y s
  let R := columnsOn Y sᶜ
  let D := R ⊔ R.map (LinearMap.mulLeft K t)
  have h₁ : LinearMap.range (scale t X) ≤ A ⊔ D := by
    apply range_columns
    intro i
    rw [column_scale]
    by_cases hi : i ∈ s
    · rw [h_in i hi]
      exact mem_sup_left (column_mem_columnsOn _ hi)
    rw [h_out i hi]
    exact mem_sup_right (mem_sup_right ⟨_,column_mem_columnsOn _ (Finset.mem_compl.mpr hi),rfl⟩)
  have h₂ : LinearMap.range Y ≤ A ⊔ D := by
    apply range_columns
    intro i
    by_cases hi : i ∈ s
    · exact mem_sup_left (column_mem_columnsOn _ hi)
    exact mem_sup_right (mem_sup_left (column_mem_columnsOn _ (Finset.mem_compl.mpr hi)))
  have h₃ := finrank_mono (sup_le h₁ h₂)
  have h₄ := finrank_sup_add_finrank_inf_eq A D
  have h₅ : finrank K A = 3 := (columnsOn_rank Y s h.swap.injective).trans hs
  unfold width at hw
  change n-1 ≤ finrank K D
  omega

#print axioms equal_of_range
#print axioms exception_count
#print axioms remaining_growth

end Triple

#print axioms range_columns
#print axioms equal_of_columns

end BinaryAnchor
