import HullPairSpace

/-!
# Three exceptional coordinates

If every coordinate is active on the intersection, the comparison map
acts diagonally there. Two exceptional coordinates have the same binary
diagonal entry, but their coordinate plane meets the intersection.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
local notation "K" => ZMod 2

/-- Span of the columns at the selected indices. -/
def columnsOn (Y : (Fin n → ZMod 2) →ₗ[K] L) (s : Finset (Fin n)) : Submodule K L :=
  span K (column Y '' (s : Set (Fin n)))

theorem column_mem_columnsOn (Y : (Fin n → ZMod 2) →ₗ[K] L) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ s) : column Y i ∈ columnsOn Y s :=
  subset_span ⟨i, hi, rfl⟩

theorem columnsOn_le_range (Y : (Fin n → ZMod 2) →ₗ[K] L) (s : Finset (Fin n)) :
    columnsOn Y s ≤ LinearMap.range Y := by
  apply span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  exact ⟨Pi.single i 1, rfl⟩

theorem columnsOn_rank (Y : (Fin n → ZMod 2) →ₗ[K] L) (s : Finset (Fin n))
    (hY : Function.Injective Y) : finrank K (columnsOn Y s) = s.card := by
  let v : ↥s → L := fun i => column Y i
  have hv : LinearIndependent K v := by
    have hb := (Pi.linearIndependent_single_one (Fin n) K).comp
      (fun i : ↥s => i.val) Subtype.val_injective
    exact hb.map' Y (LinearMap.ker_eq_bot.mpr hY)
  have he : column Y '' (s : Set (Fin n)) = Set.range v := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
  rw [columnsOn, he, finrank_span_eq_card hv, Fintype.card_coe]

namespace Three

theorem twice (x : L) : x + x = 0 := by
  have hh := congrArg (fun a : K => a • x) (show (1 : K) + 1 = 0 by decide)
  simpa only [add_smul, one_smul, zero_smul] using hh

theorem single_ne_zero (i : Fin n) : (Pi.single i 1 : (Fin n → ZMod 2)) ≠ 0 := by
  intro he
  have hh := congrFun he i
  simp at hh

theorem single_ne {i j : Fin n} (hij : i ≠ j) :
    (Pi.single i 1 : (Fin n → ZMod 2)) ≠ Pi.single j 1 := by
  intro he
  have hh := congrFun he i
  simp [Pi.single_eq_of_ne hij] at hh

private theorem two_cosets (V : Submodule K (Fin n → ZMod 2)) (hn : n ≤ finrank K V + 1)
    {a : (Fin n → ZMod 2)} (ha : a ∉ V) (b : (Fin n → ZMod 2)) : b ∈ V ∨ b - a ∈ V := by
  let U := V ⊔ span K {a}
  have hv : V ≤ U := le_sup_left
  have hh : finrank K V < finrank K U := by
    by_contra! he
    have h := Submodule.eq_of_le_of_finrank_le hv he
    apply ha
    rw [h]
    exact mem_sup_right (mem_span_singleton_self _)
  have ht : U = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega)
  have hb : b ∈ U := by rw [ht]; exact mem_top
  obtain ⟨v, hv', w, hw, rfl⟩ := mem_sup.mp hb
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hw
  rcases (show ∀ c : K, c = 0 ∨ c = 1 by decide) c with rfl | rfl
  · left
    simpa using hv'
  · right
    simpa using hv'

structure Data (X Y : (Fin n → ZMod 2) →ₗ[K] L) (φ : (Fin n → ZMod 2) →ₗ[K] (Fin n → ZMod 2)) (V : Submodule K (Fin n → ZMod 2))
    (s : Finset (Fin n)) (t : L) : Prop where
  xinj : Function.Injective X
  yinj : Function.Injective Y
  dim : n ≤ finrank K V + 1
  compare : ∀ v ∈ V, X v = Y (φ v)
  commute : ∀ v ∈ V, ∀ w ∈ V, φ v * w = φ w * v
  size : s.card = 3
  nonzero : t ≠ 0
  nonunit : t ≠ 1
  inside : ∀ i ∈ s, t * column X i = column Y i
  outside : ∀ i ∉ s, Pi.single i 1 ∈ V ∧ φ (Pi.single i 1) = Pi.single i 1

namespace Data

variable {X Y : (Fin n → ZMod 2) →ₗ[K] L} {φ : (Fin n → ZMod 2) →ₗ[K] (Fin n → ZMod 2)} {V : Submodule K (Fin n → ZMod 2)}
  {s : Finset (Fin n)} {t : L} (H : Data X Y φ V s t)

include H

theorem no_eigen {v : (Fin n → ZMod 2)} (hv : v ∈ V) (hv0 : v ≠ 0)
    (he : t * X v = Y v) (c : K) : φ v ≠ c • v := by
  intro h
  have hx : X v ≠ 0 := fun hz => hv0 (H.xinj (hz.trans (map_zero X).symm))
  have hc := H.compare v hv
  rw [h, map_smul] at hc
  rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) c with rfl | rfl
  · exact hx (by simpa using hc)
  · rw [one_smul] at hc
    exact H.nonunit (mul_right_cancel₀ hx (he.trans (by rw [one_mul, hc])))

theorem missing : ∃ p ∈ s, ∀ v ∈ V, v p = 0 := by
  classical
  by_contra hnone
  have active (i : Fin n) : ∃ v ∈ V, v i = 1 := by
    by_cases hi : i ∈ s
    · by_contra hno
      apply hnone
      refine ⟨i, hi, ?_⟩
      intro v hv
      rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) (v i) with h | h
      · exact h
      · exact (hno ⟨v, hv, h⟩).elim
    exact ⟨Pi.single i 1, (H.outside i hi).1, Pi.single_eq_same _ _⟩
  choose w hw hwi using active
  let c : (Fin n → ZMod 2) := fun i => φ (w i) i
  have diag (v : (Fin n → ZMod 2)) (hv : v ∈ V) : φ v = c * v := by
    funext i
    have he := congrFun (H.commute v hv (w i) (hw i)) i
    simpa only [Pi.mul_apply, hwi i, mul_one, c] using he
  have axis (i : Fin n) : c * Pi.single i 1 = c i • (Pi.single i 1 : (Fin n → ZMod 2)) := by
    funext k
    by_cases he : k = i
    · subst k
      simp
    simp [Pi.single_eq_of_ne he]
  have hnot (i : Fin n) (hi : i ∈ s) : (Pi.single i 1 : (Fin n → ZMod 2)) ∉ V := by
    intro hv
    exact H.no_eigen hv (single_ne_zero i) (H.inside i hi) (c i)
      ((diag _ hv).trans (axis i))
  have hcard : Fintype.card K < Fintype.card ↥s := by
    rw [ZMod.card, Fintype.card_coe, H.size]
    decide
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : ↥s => c i) hcard
  have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hmem := (two_cosets V H.dim (hnot j j.property) (Pi.single i 1)).resolve_left
    (hnot i i.property)
  have hh : t * X ((Pi.single i.val 1 : Fin n → K) - Pi.single j.val 1) =
      Y ((Pi.single i.val 1 : Fin n → K) - Pi.single j.val 1) := by
    rw [map_sub, map_sub, mul_sub]
    exact congrArg₂ (· - ·) (H.inside i i.property) (H.inside j j.property)
  apply H.no_eigen hmem (sub_ne_zero.mpr (single_ne hij')) hh (c i)
  change c i = c j at he
  rw [diag _ hmem, mul_sub, axis, axis, he, smul_sub]

theorem contains {p : Fin n} (hp : ∀ v ∈ V, v p = 0) {i : Fin n} (hi : i ≠ p) :
    (Pi.single i 1 : (Fin n → ZMod 2)) ∈ V := by
  have hnp : (Pi.single p 1 : (Fin n → ZMod 2)) ∉ V := by
    intro he
    have := hp _ he
    simp at this
  rcases two_cosets V H.dim hnp (Pi.single i 1) with h | h
  · exact h
  have := hp _ h
  simp [Pi.single_eq_of_ne hi.symm] at this

end Data
end Three

#print axioms columnsOn_rank
#print axioms Three.Data.missing
#print axioms Three.Data.contains

end BinaryAnchor
