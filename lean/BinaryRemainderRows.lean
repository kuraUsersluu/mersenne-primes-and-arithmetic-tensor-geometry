import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The possible entries in one row over the binary field

For fixed i, at most one j has zero coefficient on uⱼ. Otherwise two
distinct entries would differ by a scalar. When the coefficient on uⱼ
is one, each choice of coefficient on uᵢ determines uⱼ uniquely.
-/

namespace BinarySubrank

open Finset

variable {L : Type} [Field L] [Algebra (ZMod 2) L] {J : Type} {u : J → L}

private theorem bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

section Independent

variable (hi : LinearIndependent (ZMod 2) (fun i : Option J => i.elim (1 : L) u))
include hi

theorem entry_injective : Function.Injective u := by
  intro i j h
  exact Option.some.inj (show some i = some j from hi.injective h)

theorem entry_ne_zero (i : J) : u i ≠ 0 := hi.ne_zero (some i)

theorem entry_ne_one (i : J) : u i ≠ 1 := by
  intro h
  exact Option.some_ne_none i (hi.injective h)

private theorem distinct_mod_scalars {j k : J} (a : ZMod 2)
    (h : u j - u k = algebraMap (ZMod 2) L a) : j = k := by
  by_contra hjk
  let v (i : Option J) := i.elim (1 : L) u
  let s : Set (Option J) := {none, some k}
  let W := Submodule.span (ZMod 2) (v '' s)
  have h₁ : (1 : L) ∈ W := Submodule.subset_span ⟨none,by simp [s],rfl⟩
  have hk : u k ∈ W := Submodule.subset_span ⟨some k,by simp [s],rfl⟩
  apply hi.notMem_span_image (s := s) (x := some j) (by simp [s,hjk])
  change u j ∈ W
  rw [sub_eq_iff_eq_add.mp h, Algebra.algebraMap_eq_smul_one]
  exact W.add_mem (W.smul_mem _ h₁) hk

private theorem unique_zero_coefficient (i : J) {j k : J} {T : L}
    (hj : ∃ a : ZMod 2, u i * u j = a • u i + T)
    (hk : ∃ a : ZMod 2, u i * u k = a • u i + T) : j = k := by
  obtain ⟨a,ha⟩ := hj
  obtain ⟨b,hb⟩ := hk
  apply distinct_mod_scalars hi (a - b)
  apply mul_left_cancel₀ (entry_ne_zero hi i)
  rw [mul_sub, ha, hb, add_sub_add_right_eq_sub, ← sub_smul,
    Algebra.smul_def, mul_comm]

variable [CharP L 2]

private theorem shifted_ne_zero (i : J) : u i + 1 ≠ 0 := by
  rw [Ne, CharTwo.add_eq_zero]
  exact entry_ne_one hi i

private theorem unique_shifted (i : J) {j k : J} {c : L}
    (hj : (u i + 1) * u j = c) (hk : (u i + 1) * u k = c) : j = k :=
  entry_injective hi (mul_left_cancel₀ (shifted_ne_zero hi i) (hj.trans hk.symm))

end Independent

variable [CharP L 2]

private theorem row_cases {x y T : L}
    (h : ∃ a b : ZMod 2, x * y = a • x + b • y + T) :
    (∃ a : ZMod 2, x * y = a • x + T) ∨ (x + 1) * y = x + T ∨ (x + 1) * y = T := by
  obtain ⟨a,b,he⟩ := h
  rcases bit b with rfl | rfl
  · exact .inl ⟨a,by simpa only [zero_smul, add_zero] using he⟩
  rw [one_smul] at he
  right
  rw [add_mul, one_mul, he, add_right_comm (a • x + y), CharTwo.add_cancel_right]
  rcases bit a with rfl | rfl
  · exact .inr (by rw [zero_smul, zero_add])
  · exact .inl (by rw [one_smul])

/-- Three other entries in a row force one with coefficients (0,1). -/
theorem row_successor [DecidableEq J] {s : Finset J} (hs : s.card = 4)
    (hi : LinearIndependent (ZMod 2) (fun i : Option J => i.elim (1 : L) u))
    {T : L} (i : J) (hmem : i ∈ s)
    (h : ∀ j, i ≠ j → ∃ a b : ZMod 2, u i * u j = a • u i + b • u j + T) :
    ∃ j ∈ s, i ≠ j ∧ (u i + 1) * u j = T := by
  classical
  by_contra hn
  let A := (s.erase i).filter fun j => (u i + 1) * u j = u i + T
  have ha : A.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro j k hj hk
    exact unique_shifted hi i (mem_filter.mp hj).2 (mem_filter.mp hk).2
  have hz (j : J) (hj : j ∈ s.erase i \ A) : ∃ a : ZMod 2, u i * u j = a • u i + T := by
    obtain ⟨hj,hA⟩ := mem_sdiff.mp hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj
    rcases row_cases (h j hne.symm) with h0 | h1 | h2
    · exact h0
    · exact (hA (mem_filter.mpr ⟨hj,h1⟩)).elim
    · exact (hn ⟨j,hm,hne.symm,h2⟩).elim
  have hb : (s.erase i \ A).card ≤ 1 :=
    card_le_one_iff.mpr fun {j k} hj hk => unique_zero_coefficient hi i (hz j hj) (hz k hk)
  have hc := card_sdiff_add_card_eq_card (show A ⊆ s.erase i from filter_subset _ _)
  rw [card_erase_of_mem hmem,hs] at hc
  omega

/-- With no remainder, all other indices would have coefficients (1,1),
so one fixed row cannot contain two distinct other indices. -/
theorem no_line [Fintype J] [DecidableEq J] (hn : 3 ≤ Fintype.card J)
    (hi : LinearIndependent (ZMod 2) (fun i : Option J => i.elim (1 : L) u))
    (a : J) (h : ∀ i, a ≠ i → ∃ s t : ZMod 2, u a * u i = s • u a + t • u i) :
    False := by
  have he (i : J) (ha : a ≠ i) : (u a + 1) * u i = u a := by
    obtain ⟨s,t,hs⟩ := h i ha
    rcases row_cases (T := 0) (x := u a) (y := u i) ⟨s,t,by rw [add_zero,hs]⟩ with h0|h1|h2
    · obtain ⟨b,hb⟩ := h0
      rw [add_zero] at hb
      rcases bit b with rfl | rfl
      · rw [zero_smul] at hb
        exact (mul_ne_zero (entry_ne_zero hi a) (entry_ne_zero hi i) hb).elim
      · rw [one_smul] at hb
        exact (entry_ne_one hi i (mul_left_cancel₀ (entry_ne_zero hi a)
          (hb.trans (mul_one _).symm))).elim
    · rwa [add_zero] at h1
    · exact (mul_ne_zero (shifted_ne_zero hi a) (entry_ne_zero hi i) h2).elim
  have hc : 1 < (univ.erase a).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨i,hi',j,hj,hij⟩ := one_lt_card.mp hc
  exact hij (unique_shifted hi a (he i (mem_erase.mp hi').1.symm)
    (he j (mem_erase.mp hj).1.symm))

#print axioms entry_injective
#print axioms entry_ne_zero
#print axioms entry_ne_one
#print axioms row_successor
#print axioms no_line

end BinarySubrank
