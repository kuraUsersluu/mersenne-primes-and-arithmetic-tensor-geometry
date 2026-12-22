import AnchorData

/-!
# The image of a translate of the kernel

The image has dimension at most one. A translated product producing
the q-th standard vector forces every other coordinate to vanish.
-/

namespace BinaryAnchor.Triple

open Module Submodule ProductSpaces BinaryHull
local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

theorem outside_coordinates (Y : (Fin n → K) →ₗ[K] L) (s : Finset (Fin n))
    {w : L} (hw : w ∈ span K (column Y '' (↑sᶜ : Set (Fin n)))) :
    ∃ a, Y a = w ∧ ∀ i ∈ s, a i = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j ∉ s := Finset.mem_compl.mp hj
    refine ⟨Pi.single j 1, rfl, ?_⟩
    intro i hi
    exact Pi.single_eq_of_ne (show i ≠ j from fun he => hj' (he ▸ hi)) _
  | zero => exact ⟨0, map_zero Y, fun _ _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, rfl, hu⟩ := ha
    obtain ⟨v, rfl, hv⟩ := hb
    refine ⟨u+v, map_add Y u v, ?_⟩
    intro i hi
    rw [Pi.add_apply, hu i hi, hv i hi, zero_add]
  | smul c a _ ha =>
    obtain ⟨u, rfl, hu⟩ := ha
    refine ⟨c • u, map_smul Y c u, ?_⟩
    intro i hi
    rw [Pi.smul_apply, hu i hi, smul_zero]

theorem inverse_growth (U : Submodule K L) {t : L} (ht : t ≠ 0) :
    finrank K ↥(U ⊔ U.map (LinearMap.mulLeft K t⁻¹)) =
      finrank K ↥(U ⊔ U.map (LinearMap.mulLeft K t)) := by
  have he : (LinearMap.mulLeft K t).comp (LinearMap.mulLeft K t⁻¹) = LinearMap.id := by
    ext x
    exact mul_inv_cancel_left₀ ht x
  rw [← translate_dim (U ⊔ U.map (LinearMap.mulLeft K t⁻¹)) ht,
    Submodule.map_sup, ← Submodule.map_comp, he, Submodule.map_id, sup_comm]

variable [FiniteDimensional K L]

theorem shift_direction (D : L →ₗ[K] (Fin n → K)) {t : L} {q : Fin n}
    (hU : finrank K (LinearMap.ker D) = n + 1)
    (hsum : finrank K ↥(LinearMap.ker D ⊔
      (LinearMap.ker D).map (LinearMap.mulLeft K t)) ≤ n + 2)
    {a : L} (ha : D a = 0) (hq : D (t * a) = Pi.single q 1)
    {x : L} (hx : D x = 0) {i : Fin n} (hi : i ≠ q) :
    D (t * x) i = 0 := by
  let U := LinearMap.ker D
  let S := U ⊔ U.map (LinearMap.mulLeft K t)
  have hle : LinearMap.ker D ≤ S := le_sup_left
  have hd := dimension_map_kernel D S
  rw [inf_eq_right.mpr hle, hU] at hd
  change finrank K S ≤ n + 2 at hsum
  have hdim : finrank K (S.map D) ≤ 1 := by omega
  have hmem : (Pi.single q 1 : Fin n → K) ∈ S.map D :=
    ⟨t*a, mem_sup_right ⟨a, ha, rfl⟩, hq⟩
  have hspan : span K {Pi.single q 1} ≤ S.map D := by
    apply span_le.mpr
    intro x hx
    obtain rfl : x = Pi.single q 1 := hx
    exact hmem
  have hne : (Pi.single q 1 : Fin n → K) ≠ 0 := by
    intro h
    have := congrFun h q
    simp at this
  have he := Submodule.eq_of_le_of_finrank_le hspan
    (by rw [finrank_span_singleton hne]; exact hdim)
  have hx' : D (t*x) ∈ S.map D := ⟨t*x, mem_sup_right ⟨x, hx, rfl⟩, rfl⟩
  rw [← he] at hx'
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hx'
  rw [← hc, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]

#print axioms outside_coordinates
#print axioms inverse_growth
#print axioms shift_direction

end BinaryAnchor.Triple
