import AnchorThreeBasic
import AnchorLast

/-!
# Products between the two groups of columns

For i inside the exceptional set and j outside it, multiplying
yᵢ yⱼ by t⁻¹ gives xᵢ yⱼ, and multiplying yᵢ (t yⱼ) by t⁻¹
gives xⱼ yᵢ. Both products have zero output.
-/

namespace BinaryAnchor.Triple

open Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}

theorem exception_products (h : Triple X Y Z f) {s : Finset (Fin n)} {t : L}
    (ht : t ≠ 0) (h_in : ∀ i ∈ s, t * column X i = column Y i)
    (h_out : ∀ i ∉ s, column X i = column Y i) :
    (columnsOn Y s * (columnsOn Y sᶜ ⊔ (columnsOn Y sᶜ).map (LinearMap.mulLeft K t))).map
      (LinearMap.mulLeft K t⁻¹) ≤ LinearMap.ker (output f Z) := by
  let V := (LinearMap.ker (output f Z)).comap (LinearMap.mulLeft K t⁻¹)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  intro a ha b hb
  suffices columnsOn Y s ≤ V.comap (LinearMap.mulRight K b) from this ha
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  suffices columnsOn Y sᶜ ⊔ (columnsOn Y sᶜ).map (LinearMap.mulLeft K t) ≤
      V.comap (LinearMap.mulLeft K (column Y i)) from this hb
  refine sup_le (span_le.mpr ?_) (Submodule.map_le_iff_le_comap.mpr (span_le.mpr ?_))
  · rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun he => Finset.mem_compl.mp hj (he ▸ hi)
    change output f Z (t⁻¹ * (column Y i * column Y j)) = 0
    rw [← mul_assoc, ← h_in i hi, inv_mul_cancel_left₀ ht, h.output_cross_zero hij]
  · rintro _ ⟨j, hj, rfl⟩
    have hj' : j ∉ s := Finset.mem_compl.mp hj
    have hji : j ≠ i := fun he => hj' (he.symm ▸ hi)
    change output f Z (t⁻¹ * (column Y i * (t * column Y j))) = 0
    rw [mul_left_comm (column Y i) t, inv_mul_cancel_left₀ ht, mul_comm, ← h_out j hj',
      h.output_cross_zero hji]

#print axioms exception_products

end BinaryAnchor.Triple
