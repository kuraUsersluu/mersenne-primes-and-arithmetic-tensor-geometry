import HullPencils
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Applying the common kernel lemma to a vector-valued pairing

Use the entries in one fixed row as the first arguments of the pairing.
Deleting this row leaves a triple identity on the remaining vertices.
-/

namespace BinaryHull

open Module Submodule

local notation "K" => ZMod 2

variable {ι W D : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup D] [Module K D]

/-- A nondegenerate vector-valued pairing cannot satisfy the four-index
identity on this array. The diagonal is unused. -/
theorem vector_plane_impossible [Fintype ι] [FiniteDimensional K W]
    (hc : 6 ≤ Fintype.card ι) (hw : finrank K W = 2)
    (b : W →ₗ[K] W →ₗ[K] D) (p : ι → ι → W)
    (hb : ∀ x y, b x y = b y x)
    (hn : ∀ x, (∀ y, b x y = 0) → x = 0)
    (hp : ∀ i j, p i j = p j i)
    (hspan : ∀ k, Submodule.span K {w | ∃ i, i ≠ k ∧ p k i = w} = ⊤)
    (hdiff : ∀ i h, i ≠ h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n)
    (hfour : ∀ k i m n, k ≠ i → k ≠ m → k ≠ n → i ≠ m → i ≠ n → m ≠ n →
      b (p k i) (p m n) = b (p k m) (p i n)) : False := by
  classical
  obtain ⟨k, _, _⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  let J := {i : ι // i ≠ k}
  have hc' : 4 ≤ Fintype.card J := by
    change 4 ≤ Fintype.card {i : ι // ¬i = k}
    rw [Fintype.card_subtype_compl (fun i : ι => i = k), Fintype.card_subtype_eq]
    omega
  let q : J → W →ₗ[K] D := fun i => b (p k i)
  let a : J → J → W := fun i h => p i h
  have hq : finrank K (Submodule.span K (Set.range q)) ≤ 2 := by
    have hle : Submodule.span K (Set.range q) ≤ LinearMap.range b := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨p k i, rfl⟩
    have h := finrank_mono hle
    have hf := b.finrank_range_add_finrank_ker
    omega
  have hinj : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).mpr
    intro w he
    exact hn w fun y => by rw [he, LinearMap.zero_apply]
  have hz (i : J) (hi : q i = 0) :
      Submodule.span K {w | ∃ j, j ≠ i ∧ a i j = w} = ⊤ := by
    have he : p k i = 0 := hinj (hi.trans (map_zero b).symm)
    apply top_unique
    rw [← hspan i.val]
    apply span_le.mpr
    rintro _ ⟨j, hji, rfl⟩
    by_cases hjk : j = k
    · rw [hjk, hp i.val, he]
      exact Submodule.zero_mem _
    exact subset_span ⟨⟨j, hjk⟩, fun e => hji (congrArg Subtype.val e), rfl⟩
  have hd (i h : J) (hih : i ≠ h) (he : q i = q h) :
      ∃ n, n ≠ i ∧ n ≠ h ∧ a i n ≠ a h n := by
    have hk : p k i = p k h := hinj he
    obtain ⟨n, hni, hnh, hne⟩ := hdiff i.val h.val (fun e => hih (Subtype.ext e))
    have hnk : n ≠ k := by
      intro e
      apply hne
      rw [e, hp i.val, hp h.val, hk]
    exact ⟨⟨n, hnk⟩, fun e => hni (congrArg Subtype.val e),
      fun e => hnh (congrArg Subtype.val e), hne⟩
  have ht (i j l : J) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      q i (a j l) = q j (a i l) :=
    hfour k i j l i.property.symm j.property.symm l.property.symm
      (fun e => hij (Subtype.ext e)) (fun e => hil (Subtype.ext e)) (fun e => hjl (Subtype.ext e))
  obtain ⟨w, hw0, hqw⟩ := pencil_common_kernel a q hc' hw hq
    (fun i j => hp i j) hz hd ht
  have hle : Submodule.span K {v | ∃ i, i ≠ k ∧ p k i = v} ≤ LinearMap.ker (b w) := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hb]
    exact hqw ⟨i, hi⟩
  rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hw0 (hn w fun y => by rw [hle, LinearMap.zero_apply])

#print axioms vector_plane_impossible

end BinaryHull
