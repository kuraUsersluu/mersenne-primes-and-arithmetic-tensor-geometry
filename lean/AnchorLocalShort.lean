import AnchorLocalOrtho

/-!
# A common element supported on two coordinates in every list

At any fixed index, two nonzero coordinate functionals on the common
intersection are proportional. Choosing one of them for each index gives
an injection into the m-dimensional binary space. In codimension two,
that space modulo the image has only four elements. Two different
coordinate vectors have the same image in the quotient.
-/

namespace BinaryAnchor

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}

namespace LocalData

variable (h : LocalData X Y Z f)

private theorem vanishes {V : Type} [AddCommGroup V] [Module K V] {r s : V →ₗ[K] K}
    (hr : r ≠ 0) (hrs : ∀ x y, r x * s y = r y * s x) {x : V} (hx : r x = 0) :
    s x = 0 := by
  by_contra hs
  apply hr
  ext y
  have he := hrs y x
  rw [hx, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hs

private theorem select_coordinate {V : Type} [AddCommGroup V] [Module K V]
    (r s t : V →ₗ[K] K) (hrs : ∀ x y, r x * s y = r y * s x)
    (hrt : ∀ x y, r x * t y = r y * t x) (hst : ∀ x y, s x * t y = s y * t x) :
    ∃ g : V →ₗ[K] K, ∀ x, g x = 0 → r x = 0 ∧ s x = 0 ∧ t x = 0 := by
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · exact ⟨t, fun _ hx => ⟨by rw [hr, LinearMap.zero_apply], by rw [hs, LinearMap.zero_apply], hx⟩⟩
    exact ⟨s, fun _ hx => ⟨by rw [hr, LinearMap.zero_apply], hx, vanishes hs hst hx⟩⟩
  exact ⟨r, fun _ hx => ⟨hx, vanishes hr hrs hx, vanishes hr hrt hx⟩⟩

private theorem short_word (hm : 6 ≤ m) (S : Submodule K (Fin m → K)) (hs : finrank K S = m - 2) :
    ∃ p q : Fin m, p ≠ q ∧ Pi.single p 1 - Pi.single q 1 ∈ S := by
  letI := Fintype.ofFinite ((Fin m → K) ⧸ S)
  have hdim : finrank K ((Fin m → K) ⧸ S) = 2 := by
    have he := S.finrank_quotient_add_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at he
    omega
  have hc : Fintype.card ((Fin m → K) ⧸ S) < Fintype.card (Fin m) := by
    rw [Module.card_eq_pow_finrank («K» := K), ZMod.card, hdim, Fintype.card_fin]
    omega
  obtain ⟨p, q, hpq, he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin m => S.mkQ (Pi.single i 1)) hc
  exact ⟨p, q, hpq, (Submodule.Quotient.eq S).mp he⟩

variable [FiniteDimensional K L] (hm : 6 ≤ m) (hd : finrank K L = 2 * m + 3)

include h hm hd

theorem short_common (hyz : finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z) = m - 2) :
    ∃ p q : Fin m, p ≠ q ∧ ∃ e : L, e ≠ 0 ∧ e ∈ LinearMap.range X ∧
      e ∈ LinearMap.range Y ∧ e ∈ LinearMap.range Z ∧
      ∀ i, i ≠ p → i ≠ q → coeff X e i = 0 ∧ coeff Y e i = 0 ∧ coeff Z e i = 0 := by
  let E := LinearMap.range Y ⊓ LinearMap.range Z
  have he : E ≤ LinearMap.range X := h.inf_le_of_minimal hm hd hyz
  let c (R : (Fin m → K) →ₗ[K] L) (i : Fin m) : E →ₗ[K] K :=
    (LinearMap.proj i).comp ((coeff R).domRestrict E)
  have hg (i : Fin m) : ∃ g : E →ₗ[K] K, ∀ x : E, g x = 0 →
      coeff X x.val i = 0 ∧ coeff Y x.val i = 0 ∧ coeff Z x.val i = 0 :=
    select_coordinate (c X i) (c Y i) (c Z i)
      (fun x y => h.cross (he x.property) x.property.1 (he y.property) y.property.1 i)
      (fun x y => h.swap23.cross (he x.property) x.property.2 (he y.property) y.property.2 i)
      (fun x y => h.cycle.cross x.property.1 x.property.2 y.property.1 y.property.2 i)
  choose g hg' using hg
  let F : E →ₗ[K] (Fin m → K) := LinearMap.pi g
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have hz : coeff X x.val = 0 := funext fun i => (hg' i x (congrFun hx i)).1
    apply Subtype.ext
    change x.val = 0
    rw [← h.reconstruct (he x.property), hz, map_zero]
  have hr : finrank K (LinearMap.range F) = m - 2 := by
    rw [LinearMap.finrank_range_of_inj hi]
    exact hyz
  obtain ⟨p, q, hpq, x, hx⟩ := short_word hm (LinearMap.range F) hr
  refine ⟨p, q, hpq, x.val, ?_, he x.property, x.property.1, x.property.2, ?_⟩
  · intro hz
    have he' : x = 0 := Subtype.ext hz
    rw [he', map_zero] at hx
    have hp := congrFun hx p
    simp [Pi.single_eq_of_ne hpq] at hp
  intro i hip hiq
  apply hg' i x
  change F x i = 0
  rw [hx]
  simp [Pi.single_eq_of_ne hip, Pi.single_eq_of_ne hiq]

#print axioms short_common

end LocalData

end BinaryAnchor
