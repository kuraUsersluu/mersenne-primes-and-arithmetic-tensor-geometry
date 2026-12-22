import AnchorLocalBasic

/-!
# Ranks of two spaces of inputs for multiplication by e

Let A and B consist of inputs for which eX(u) and eZ(w) stay in
the respective ranges. On every active position of B, the corresponding
coordinate of eX(u) either vanishes on A or agrees with u on A.
The first set of positions also vanishes on e if B is zero on its support.
Since e is outside eX(A), this saves one more dimension.
-/

namespace BinaryAnchor.LocalData

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}
variable {e : L} {s : Finset (Fin m)}
variable {A B : Submodule K (Fin m → K)}

private def box (t : Finset (Fin m)) : Submodule K (Fin m → K) where
  carrier := {u | ∀ i ∉ t, u i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv i hi
    rw [Pi.add_apply, hu i hi, hv i hi, zero_add]
  smul_mem' := by
    intro a u hu i hi
    rw [Pi.smul_apply, hu i hi, smul_zero]

private theorem box_rank (t : Finset (Fin m)) : finrank K (box t) ≤ t.card := by
  let r : box t →ₗ[K] (↥t → K) := {
    toFun := fun u i => u.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro u hu
    apply Subtype.ext
    funext i
    by_cases hit : i ∈ t
    · exact congrFun hu ⟨i, hit⟩
    exact u.property i hit
  have h := finrank_le (LinearMap.range r)
  rwa [LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_coe] at h

variable (h : LocalData X Y Z f)

include h

theorem action_cross {u w : Fin m → K} (hu : e * X u ∈ LinearMap.range X)
    (hw : e * Z w ∈ LinearMap.range Z) (i : Fin m) :
    coeff X (e * X u) i * w i = u i * coeff Z (e * Z w) i := by
  rw [← h.swap23.read_last _ _ i, ← h.swap23.read_last u _ i,
    h.reconstruct hu, h.cycle.cycle.reconstruct hw, mul_comm e (X u), mul_assoc (X u) e (Z w)]

private theorem action_cases (ha : ∀ u ∈ A, e * X u ∈ LinearMap.range X)
    (hb : ∀ w ∈ B, e * Z w ∈ LinearMap.range Z) {i : Fin m}
    (hi : ∃ w ∈ B, w i ≠ 0) :
    (∀ u ∈ A, coeff X (e * X u) i = 0) ∨ (∀ u ∈ A, coeff X (e * X u) i = u i) := by
  obtain ⟨w, hw, hw0⟩ := hi
  have hwi := ((show ∀ a : K, a = 0 ∨ a = 1 by decide) (w i)).resolve_left hw0
  have hc (u) (hu : u ∈ A) := h.action_cross (ha u hu) (hb w hw) i
  rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) (coeff Z (e * Z w) i) with hz | hz
  · left
    intro u hu
    simpa only [hwi, mul_one, hz, mul_zero] using hc u hu
  right
  intro u hu
  simpa only [hwi, mul_one, hz] using hc u hu

private theorem action_ranks (he : e ≠ 0) (hx : e ∈ LinearMap.range X)
    (ha : ∀ u ∈ A, e * X u ∈ LinearMap.range X)
    (t r : Finset (Fin m)) (het : ∀ i ∈ t, coeff X e i = 0)
    (ht : ∀ i ∈ t, ∀ u ∈ A, coeff X (e * X u) i = 0)
    (hr : ∀ i ∈ r, ∀ u ∈ A, coeff X (e * X u) i = u i) :
    finrank K A + t.card < m ∧ finrank K A + r.card ≤ m := by
  let F : A →ₗ[K] (Fin m → K) :=
    ((coeff X).comp ((LinearMap.mulLeft K e).comp X)).domRestrict A
  have hF (u : A) : X (F u) = e * X u.val := h.reconstruct (ha _ u.property)
  have hi : Function.Injective F := by
    intro u v huv
    apply Subtype.ext
    exact h.injective (mul_left_cancel₀ he (by rw [← hF u, ← hF v, huv]))
  have h1 : ∀ u, X u ≠ 1 := by
    intro u hu
    exact one_ne_zero (h.one.symm.trans (hu ▸ h.x0 u))
  have hlt : LinearMap.range F < box tᶜ := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨u, rfl⟩ i hi'
      exact ht i (by simpa using hi') _ u.property
    intro hle
    obtain ⟨u, hu⟩ := hle (show coeff X e ∈ box tᶜ from fun i hi' => het i (by simpa using hi'))
    exact h1 u.val (mul_left_cancel₀ he (by rw [← hF u, hu, h.reconstruct hx, mul_one]))
  let G : A →ₗ[K] (Fin m → K) := F - A.subtype
  have hG (u : A) : X (G u) = (e - 1) * X u.val := by
    change X (F u - u.val) = _
    rw [map_sub, hF, sub_mul, one_mul]
  have he1 : e - 1 ≠ 0 := sub_ne_zero.mpr fun he' =>
    h1 (coeff X e) ((h.reconstruct hx).trans he')
  have hj : Function.Injective G := by
    intro u v huv
    apply Subtype.ext
    exact h.injective (mul_left_cancel₀ he1 (by rw [← hG u, ← hG v, huv]))
  have hle : LinearMap.range G ≤ box rᶜ := by
    rintro _ ⟨u, rfl⟩ i hi'
    exact sub_eq_zero.mpr (hr i (by simpa using hi') _ u.property)
  have ht' := (finrank_lt_finrank_of_lt hlt).trans_le (box_rank _)
  have hr' := (finrank_mono hle).trans (box_rank _)
  rw [LinearMap.finrank_range_of_inj hi, Finset.card_compl, Fintype.card_fin] at ht'
  rw [LinearMap.finrank_range_of_inj hj, Finset.card_compl, Fintype.card_fin] at hr'
  have hrc := Finset.card_le_univ r
  rw [Fintype.card_fin] at hrc
  omega

theorem support_bound_of_spaces (he : e ≠ 0) (hx : e ∈ LinearMap.range X)
    (hs : ∀ i ∉ s, coeff X e i = 0)
    (hA : ∀ u ∈ A, (∀ i ∈ s, u i = 0) ∧ e * X u ∈ LinearMap.range X)
    (hB : ∀ w ∈ B, (∀ i ∈ s, w i = 0) ∧ e * Z w ∈ LinearMap.range Z) :
    2 * finrank K A + finrank K B + 1 ≤ 2 * m := by
  classical
  let I := Finset.univ.filter fun i => ∃ w ∈ B, w i ≠ 0
  let t := I.filter fun i => ∀ u ∈ A, coeff X (e * X u) i = 0
  have ht : t ⊆ I := Finset.filter_subset _ _
  have hb : B ≤ box I := by
    intro w hw i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hw, hn⟩)
  have hb' := (finrank_mono hb).trans (box_rank I)
  have ha (u) (hu : u ∈ A) := (hA u hu).2
  have hz (w) (hw : w ∈ B) := (hB w hw).2
  have het : ∀ i ∈ t, coeff X e i = 0 := by
    intro i hi
    obtain ⟨w, hw, hwi⟩ := (Finset.mem_filter.mp (ht hi)).2
    exact hs i fun his => hwi ((hB w hw).1 i his)
  have hr : ∀ i ∈ I \ t, ∀ u ∈ A, coeff X (e * X u) i = u i := by
    intro i hi
    obtain ⟨hI, hnot⟩ := Finset.mem_sdiff.mp hi
    exact (h.action_cases ha hz (Finset.mem_filter.mp hI).2).resolve_left fun h0 =>
      hnot (Finset.mem_filter.mpr ⟨hI, h0⟩)
  obtain ⟨h₀, h₁⟩ := h.action_ranks he hx ha t (I \ t) het
    (fun _ hi => (Finset.mem_filter.mp hi).2) hr
  have hc := Finset.card_sdiff_add_card_eq_card ht
  omega

#print axioms action_cross
#print axioms support_bound_of_spaces

end BinaryAnchor.LocalData
