import MultProductUpper

/-!
# Linear functionals on a product of fields

On each factor fix a nonzero K-linear functional. Pairing two
elements of the product by applying these functionals to their
coordinatewise product identifies the product with its dual. This
also identifies the third list in a diagonal restriction with the
list of linear functionals applied to the multiplication output.
-/

namespace MultProduct

open Finset Module TraceSubrank

variable {K : Type} [Field K] {ι : Type} [Fintype ι] {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] (φ : ∀ i, L i →ₗ[K] K)

/-- The map z ↦ (w ↦ ∑ φᵢ(wᵢ zᵢ)). -/
noncomputable def toDual : (∀ i, L i) →ₗ[K] Dual K (∀ i, L i) where
  toFun z := middle K L φ univ 1 z
  map_add' v z := by
    ext w
    change form K L φ univ 1 w (v + z) = form K L φ univ 1 w v + form K L φ univ 1 w z
    simp only [form, Pi.add_apply, mul_add, map_add, sum_add_distrib]
  map_smul' c z := by
    ext w
    change form K L φ univ 1 w (c • z) = c • form K L φ univ 1 w z
    simp only [form, Pi.smul_apply, mul_smul_comm, map_smul, smul_sum]

theorem toDual_apply (z w : ∀ i, L i) :
    toDual φ z w = ∑ i, φ i (w i * z i) := by
  change form K L φ univ 1 w z = _
  simp only [form, Pi.one_apply, one_mul]

theorem toDual_single [DecidableEq ι] (z : ∀ i, L i) (i : ι) (c : L i) :
    toDual φ z (Pi.single i c) = φ i (c * z i) := by
  rw [toDual_apply, sum_eq_single_of_mem i (mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul, map_zero]

/-- A component of z is nonzero precisely when the corresponding
functional is nonzero on that factor. -/
theorem component_iff [DecidableEq ι] (hφ : ∀ i, φ i ≠ 0) (z : ∀ i, L i) (i : ι) :
    z i ≠ 0 ↔ ∃ c : L i, toDual φ z (Pi.single i c) ≠ 0 := by
  constructor
  · intro hn
    by_contra he
    apply hφ i
    ext c
    have hv : toDual φ z (Pi.single i (c / z i)) = 0 :=
      Classical.byContradiction fun h => he ⟨_, h⟩
    rwa [toDual_single, div_mul_cancel₀ _ hn] at hv
  · rintro ⟨c,hc⟩ hz
    rw [toDual_single, hz, mul_zero, map_zero] at hc
    exact hc rfl

theorem toDual_injective (hφ : ∀ i, φ i ≠ 0) : Function.Injective (toDual φ) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  funext i
  change z i = 0
  by_contra hn
  obtain ⟨c,hc⟩ := (component_iff φ hφ z i).mp hn
  exact hc (by rw [hz, LinearMap.zero_apply])

variable [∀ i, FiniteDimensional K (L i)]

/-- Unique representation of any linear functional, including when some
extensions are inseparable. -/
theorem representation (hφ : ∀ i, φ i ≠ 0) (D : Dual K (∀ i, L i)) :
    ∃! z : ∀ i, L i, ∀ w, D w = ∑ i, φ i (w i * z i) := by
  have hs : Function.Surjective (toDual φ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp (toDual_injective φ hφ)
  obtain ⟨z,hz⟩ := hs D
  refine ⟨z, fun w => by rw [← hz, toDual_apply], ?_⟩
  intro v hv
  apply toDual_injective φ hφ
  rw [hz]
  ext w
  exact (toDual_apply φ v w).trans (hv w).symm

variable {J : Type} [DecidableEq J] {x y : J → ∀ i, L i}
  {D : J → Dual K (∀ i, L i)}

/-- The first two lists are kept fixed. Each output functional has a
unique representative in the third list. -/
theorem multiplication (hφ : ∀ i, φ i ≠ 0)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) :
    ∃ z : J → ∀ i, L i, (∀ k, D k = toDual φ (z k)) ∧
      MultProduct.Diagonal K L φ univ x y z := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice fun k => (representation φ hφ (D k)).exists
  refine ⟨z, ?_, ?_⟩
  · intro k
    ext w
    rw [toDual_apply, hz]
  · intro i j k
    exact (hz k (x i * y j)).symm.trans (h i j k)

theorem multiplication_upper [Fintype J] (hφ : ∀ i, φ i ≠ 0)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) :
    Fintype.card J ≤ ∑ i, (finrank K (L i) + 1) / 2 := by
  obtain ⟨z,_,hd⟩ := multiplication φ hφ h
  exact upper K L φ univ (fun i _ => hφ i) J x y z hd

#print axioms toDual_apply
#print axioms toDual_single
#print axioms component_iff
#print axioms toDual_injective
#print axioms representation
#print axioms multiplication
#print axioms multiplication_upper

end MultProduct
