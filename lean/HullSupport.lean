import HullFixed

/-!
# A short vector compatible with a second list of coordinates

For V of codimension at most two, retain the coordinates which occur on V.
Require φ(v) to be supported on these coordinates. The resulting space has
codimension at most two inside their coordinate space. Two distinct active
coordinate vectors therefore have the same image in the quotient.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ}

local notation "𝕜" => ZMod 2
local notation "B" => Fin n → ZMod 2

private def Active (V : Submodule 𝕜 (B)) (i : Fin n) : Prop :=
  ∃ v ∈ V, v i ≠ 0

private def supported (V : Submodule 𝕜 (B)) : Submodule 𝕜 (B) where
  carrier := {v | ∀ i, ¬ Active V i → v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro u v hu hv i hi
    rw [Pi.add_apply,hu i hi,hv i hi,zero_add]
  smul_mem' := by
    intro a v hv i hi
    rw [Pi.smul_apply,hv i hi,smul_zero]

private theorem le_supported (V : Submodule 𝕜 (B)) : V ≤ supported V := by
  intro v hv i hi
  by_contra hn
  exact hi ⟨v,hv,hn⟩

private theorem unit_supported (V : Submodule 𝕜 (B)) {i : Fin n} (hi : Active V i) :
    Pi.single i 1 ∈ supported V := by
  intro j hj
  exact Pi.single_eq_of_ne (show j ≠ i from fun he => hj (he.symm ▸ hi)) _

private theorem active_card (V : Submodule 𝕜 (B)) [Fintype {i // Active V i}] :
    finrank 𝕜 V ≤ Fintype.card {i // Active V i} := by
  let r : V →ₗ[𝕜] ({i // Active V i} → 𝕜) := {
    toFun := fun v i => v.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro v hv
    apply Subtype.ext
    funext i
    by_contra hi
    exact hi (congrFun hv ⟨i,⟨v.val,v.property,hi⟩⟩)
  have hd := finrank_le (LinearMap.range r)
  rwa [LinearMap.finrank_range_of_inj h,finrank_pi] at hd

theorem short_vector (hn : 7 ≤ n) (V : Submodule 𝕜 (B)) (φ : (B) →ₗ[𝕜] (B))
    (hd : n ≤ finrank 𝕜 V + 2)
    (hs : ∀ u ∈ V, ∀ v ∈ V, φ u * v = φ v * u) :
    ∃ j k : Fin n, j ≠ k ∧ Pi.single j 1 - Pi.single k 1 ∈ V ∧
      ∀ l : Fin n, l ≠ j → l ≠ k → φ (Pi.single j 1 - Pi.single k 1) l = 0 := by
  classical
  let E := supported V
  let P := V ⊓ E.comap φ
  have hPE : P ≤ E := (show P ≤ V from inf_le_left).trans (le_supported V)
  have h₁ := cut_rank V E φ
  change finrank 𝕜 V + finrank 𝕜 E ≤ finrank 𝕜 P + n at h₁
  have h₂ := dimension_map_kernel P.mkQ E
  rw [Submodule.ker_mkQ,inf_eq_right.mpr hPE] at h₂
  have h₃ : finrank 𝕜 (E.map P.mkQ) ≤ 2 := by omega
  let f : {i // Active V i} → E.map P.mkQ :=
    fun i => ⟨P.mkQ (Pi.single i.val 1),_,unit_supported V i.property,rfl⟩
  letI := Fintype.ofFinite ↥(E.map P.mkQ)
  have h₄ : Fintype.card ↥(E.map P.mkQ) < Fintype.card {i // Active V i} := by
    rw [Module.card_eq_pow_finrank (K := 𝕜),ZMod.card]
    have hb := active_card V
    have hm : 2 ^ finrank 𝕜 (E.map P.mkQ) ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) h₃
    omega
  obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f h₄
  let v : B := Pi.single j.val 1 - Pi.single k.val 1
  have hv : v ∈ P := (Submodule.Quotient.eq P).mp
    (show P.mkQ (Pi.single j.val 1) = P.mkQ (Pi.single k.val 1) from congrArg Subtype.val he)
  refine ⟨j.val,k.val,fun h => hne (Subtype.ext h),hv.1,?_⟩
  intro l hl hl'
  change φ v l = 0
  by_cases ha : Active V l
  · obtain ⟨u,hu,hul⟩ := ha
    have heq := congrFun (hs v hv.1 u hu) l
    have hvl : v l = 0 := by simp [v,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl']
    rw [Pi.mul_apply,Pi.mul_apply,hvl,mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_right hul
  · exact (show φ v ∈ supported V from hv.2) l ha

#print axioms short_vector

end BinaryHull
