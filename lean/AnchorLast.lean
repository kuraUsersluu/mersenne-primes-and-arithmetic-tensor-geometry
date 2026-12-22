import AnchorLastDirection

/-!
# The final coordinate comparison

The forward and inverse translates of the kernel can only contribute
at the exceptional indices q and p. On all other indices the binary
coordinates of w and tw therefore have the same support.
-/

namespace BinaryAnchor.Triple

open Module Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}

private theorem bit_eq (a b : K) (h : a = 0 ↔ b = 0) : a = b := by
  exact (show ∀ a b : K, (a = 0 ↔ b = 0) → a = b by decide) a b h

variable (h : Triple X Y Z f)
include h

theorem output_axis_mul (i : Fin n) (a : Fin n → K) :
    output f Z (column X i * Y a) = a i • (Pi.single i 1 : Fin n → K) := by
  rw [column, h.decode]
  funext k
  by_cases he : k = i
  · subst k
    simp
  simp [Pi.single_eq_of_ne he]

theorem output_matching (i : Fin n) :
    output f Z (column X i * column Y i) = Pi.single i 1 := by
  rw [show column Y i = Y (Pi.single i 1) from rfl, h.output_axis_mul]
  simp

theorem output_cross_zero {i j : Fin n} (hij : i ≠ j) :
    output f Z (column X i * column Y j) = 0 := by
  rw [show column Y j = Y (Pi.single j 1) from rfl, h.output_axis_mul,
    Pi.single_eq_of_ne hij, zero_smul]

variable [FiniteDimensional K L]

theorem no_shift {t : L} (s : Finset (Fin n)) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (h_in : ∀ i ∈ s, t * column X i = column Y i)
    (_h_out : ∀ i ∉ s, column X i = column Y i)
    {p q : Fin n} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    (hcol : column Y q = t * column Y p)
    (hU : finrank K (LinearMap.ker (output f Z)) = n + 1)
    (hsum : finrank K ↥(LinearMap.ker (output f Z) ⊔
      (LinearMap.ker (output f Z)).map (LinearMap.mulLeft K t)) ≤ n + 2)
    {w : L} (hw : w ∈ span K (column Y '' (↑sᶜ : Set (Fin n)))) (hw0 : w ≠ 0)
    (htw : t*w ∈ span K (column Y '' (↑sᶜ : Set (Fin n)))) : False := by
  have hc : column X q = column Y p := mul_left_cancel₀ ht ((h_in q hq).trans hcol)
  have hforward : output f Z (t * (column X p * column Y q)) = Pi.single q 1 := by
    rw [← mul_assoc, h_in p hp, ← hc, h.output_matching]
  have hback : output f Z (t⁻¹ * (column X p * column Y q)) = Pi.single p 1 := by
    rw [hcol, mul_left_comm (column X p) t, inv_mul_cancel_left₀ ht, h.output_matching]
  have hsum' := (inverse_growth (LinearMap.ker (output f Z)) ht).le.trans hsum
  obtain ⟨a, ha, hzero⟩ := outside_coordinates Y s hw
  obtain ⟨b, hb, hzero'⟩ := outside_coordinates Y s htw
  have heq : a = b := by
    funext i
    by_cases hi : i ∈ s
    · rw [hzero i hi, hzero' i hi]
    have hip : i ≠ p := fun h' => hi (h'.symm ▸ hp)
    have hiq : i ≠ q := fun h' => hi (h'.symm ▸ hq)
    have hfw : t * (column X i * Y a) = column X i * Y b := by
      rw [ha, hb, mul_left_comm]
    have hbw : t⁻¹ * (column X i * Y b) = column X i * Y a := by
      rw [← hfw, inv_mul_cancel_left₀ ht]
    apply bit_eq
    constructor
    · intro hz
      have hx : output f Z (column X i * Y a) = 0 := by
        rw [h.output_axis_mul, hz, zero_smul]
      have he := shift_direction (output f Z) hU hsum (h.output_cross_zero hpq)
        hforward hx hiq
      rw [hfw, h.output_axis_mul] at he
      simpa using he
    · intro hz
      have hx : output f Z (column X i * Y b) = 0 := by
        rw [h.output_axis_mul, hz, zero_smul]
      have he := shift_direction (output f Z) hU hsum' (h.output_cross_zero hpq)
        hback hx hip
      rw [hbw, h.output_axis_mul] at he
      simpa using he
  apply ht1
  apply mul_right_cancel₀ hw0
  rw [← hb, one_mul, ← heq, ha]

#print axioms output_axis_mul
#print axioms output_matching
#print axioms output_cross_zero
#print axioms no_shift

end BinaryAnchor.Triple
