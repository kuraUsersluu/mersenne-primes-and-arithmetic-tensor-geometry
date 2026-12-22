import AnchorSupportBase

/-!
# Encoding the common intersection

A single coordinate functional suffices at each index. Its vanishing
implies vanishing of all three coordinates at that index. The resulting
code therefore detects every nonzero element of the intersection.
-/

namespace BinaryAnchor.LocalData

open Module Submodule

local notation "K" => ZMod 2
variable {m c : ℕ} {L : Type} [Field L] [Algebra K L]
  {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K} (h : LocalData X Y Z f)

private theorem choose_form {V : Type} [AddCommGroup V] [Module K V]
    (r s t : V →ₗ[K] K) (hrs : ∀ x y, r x * s y = r y * s x)
    (hrt : ∀ x y, r x * t y = r y * t x) (hst : ∀ x y, s x * t y = s y * t x) :
    ∃ g : V →ₗ[K] K, ∀ x, g x = 0 → r x = 0 ∧ s x = 0 ∧ t x = 0 := by
  by_cases hr : ∃ y, r y ≠ 0
  · obtain ⟨y, hy⟩ := hr
    refine ⟨r, fun x hx => ⟨hx, ?_, ?_⟩⟩
    · exact (mul_eq_zero.mp (by rw [hrs y x, hx, zero_mul] : r y * s x = 0)).resolve_left hy
    exact (mul_eq_zero.mp (by rw [hrt y x, hx, zero_mul] : r y * t x = 0)).resolve_left hy
  push Not at hr
  by_cases hs : ∃ y, s y ≠ 0
  · obtain ⟨y, hy⟩ := hs
    refine ⟨s, fun x hx => ⟨hr x, hx, ?_⟩⟩
    exact (mul_eq_zero.mp (by rw [hst y x, hx, zero_mul] : s y * t x = 0)).resolve_left hy
  push Not at hs
  exact ⟨t, fun x hx => ⟨hr x, hs x, hx⟩⟩

include h

theorem common_encoding :
    let E := LinearMap.range X ⊓ (LinearMap.range Y ⊓ LinearMap.range Z)
    ∃ F : E →ₗ[K] (Fin m → K), Function.Injective F ∧
      ∀ e : E, ∀ i, F e i = 0 →
        coeff X e.val i = 0 ∧ coeff Y e.val i = 0 ∧ coeff Z e.val i = 0 := by
  intro E
  let a (R : (Fin m → K) →ₗ[K] L) (i : Fin m) : E →ₗ[K] K :=
    (LinearMap.proj i).comp ((coeff R).domRestrict E)
  have hg (i : Fin m) : ∃ g : E →ₗ[K] K, ∀ x : E, g x = 0 →
      coeff X x.val i = 0 ∧ coeff Y x.val i = 0 ∧ coeff Z x.val i = 0 :=
    choose_form (a X i) (a Y i) (a Z i)
      (fun x y => h.cross x.property.1 x.property.2.1 y.property.1 y.property.2.1 i)
      (fun x y => h.swap23.cross x.property.1 x.property.2.2 y.property.1 y.property.2.2 i)
      (fun x y => h.cycle.cross x.property.2.1 x.property.2.2 y.property.2.1 y.property.2.2 i)
  choose g hg' using hg
  let F : E →ₗ[K] (Fin m → K) := LinearMap.pi g
  refine ⟨F, (injective_iff_map_eq_zero F).mpr ?_, fun e i => hg' i e⟩
  intro e he
  have hz : coeff X e.val = 0 := funext fun i => (hg' i e (congrFun he i)).1
  apply Subtype.ext
  change e.val = 0
  rw [← h.reconstruct e.property.1, hz, map_zero]

theorem common_code [FiniteDimensional K L] (hd : finrank K L = 2*m+1+c) :
    ∃ S : Submodule K (Fin m → K), m ≤ finrank K S + c ∧
      ∀ w ∈ S, w ≠ 0 → ∃ e : L, e ≠ 0 ∧ e ∈ LinearMap.range X ∧
        e ∈ LinearMap.range Y ∧ e ∈ LinearMap.range Z ∧
        ∀ i, w i = 0 → coeff X e i = 0 ∧ coeff Y e i = 0 ∧ coeff Z e i = 0 := by
  obtain ⟨F, hi, hf⟩ := h.common_encoding
  refine ⟨LinearMap.range F, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact h.common_rank hd
  rintro _ ⟨e, rfl⟩ he
  refine ⟨e.val, ?_, e.property.1, e.property.2.1, e.property.2.2, hf e⟩
  intro h0
  exact he ((congrArg F (Subtype.ext h0 : e = 0)).trans (map_zero F))

#print axioms common_encoding
#print axioms common_code

end BinaryAnchor.LocalData
