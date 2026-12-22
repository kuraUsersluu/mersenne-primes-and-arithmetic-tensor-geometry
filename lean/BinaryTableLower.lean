import BinaryThreshold
import BinaryNine
import BinaryEleven
import BinaryTwelve
import BinaryThirteen
import BinaryFourteen
import BinaryFifteen
import BinarySixteen

/-!
# Binary multiplication through degree sixteen

The two input maps may be independent in Ordinary. Common uses one map
in both slots. Every lower bound is proved with a common list of columns.
-/

namespace BinarySubrank

open Module

/-- The upper bound for a binary extension of degree d. -/
def degreeUpper (d : ℕ) : ℕ :=
  if d ≤ 6 then (d+1) / 2 else if d ≤ 11 then d / 2 else (d-1) / 2

/-- The size constructed in each degree from 1 to 16. -/
def degreeLower (d : ℕ) : ℕ :=
  if d = 15 then 6 else degreeUpper d

section Maps

variable (L : Type) [Field L] [Algebra (ZMod 2) L]

/-- Coordinatewise multiplication obtained using two linear input maps. -/
def Ordinary (n : ℕ) : Prop :=
  ∃ (X Y : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2)),
    ∀ u v, D (X u * Y v) = u * v

/-- Coordinatewise multiplication obtained using the same map on both inputs. -/
def Common (n : ℕ) : Prop :=
  ∃ (F : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2)),
    ∀ u v, D (F u * F v) = u * v

variable {L} {n : ℕ}

theorem Common.ordinary (h : Common L n) : Ordinary L n := by
  obtain ⟨F, D, hF⟩ := h
  exact ⟨F, F, D, hF⟩

theorem Ordinary.columns (h : Ordinary L n) :
    ∃ (x y : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨X, Y, D, hD⟩ := h
  let e (i : Fin n) : Fin n → ZMod 2 := fun k => if i = k then 1 else 0
  refine ⟨X ∘ e, Y ∘ e, fun k => (LinearMap.proj k).comp D, ?_⟩
  intro i j k
  change D (X (e i) * Y (e j)) k = _
  rw [hD, Pi.mul_apply]
  simp only [e]
  split_ifs <;> simp_all

end Maps

variable {L : Type} [Field L] [Algebra (ZMod 2) L] [CharP L 2]
  [FiniteDimensional (ZMod 2) L] {d n : ℕ}

omit [CharP L 2] in
private theorem small_columns (hn : n ≤ 3) (hd : 2*n ≤ finrank (ZMod 2) L + 1) :
    ∃ (x : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  cases n with
  | zero => exact ⟨0, 0, fun i => Fin.elim0 i⟩
  | succ m =>
    let e : Fin (m+1) ≃ Option (Fin m) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, Fintype.card_fin])).symm
    obtain ⟨ξ⟩ : Nonempty (Fin m ↪ ZMod 2) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ZMod.card]; omega)
    obtain ⟨B⟩ := OddMultiplication.power_basis
      (Field.exists_primitive_element_of_finite_bot (ZMod 2) L)
    obtain ⟨x, D, h⟩ := OddMultiplication.lower B (by omega) ξ
    refine ⟨x ∘ e, D ∘ e, ?_⟩
    intro i j k
    simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)

private theorem top_columns (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16) :
    ∃ (x : Fin (degreeLower d) → L) (D : Fin (degreeLower d) → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  by_cases h7 : d ≤ 7
  · apply small_columns <;> unfold degreeLower degreeUpper <;> split_ifs <;> omega
  have cases_d : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨
      d = 14 ∨ d = 15 ∨ d = 16 := by omega
  rcases cases_d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree_eight_common hd
  · exact degree_nine_common hd
  · exact degree_ten_common hd
  · exact degree_eleven_common hd
  · exact degree_twelve_common hd
  · exact degree_thirteen_common hd
  · exact degree_fourteen_common hd
  · exact degree_fifteen_common hd
  · exact degree_sixteen_common hd

/-- Restrict the common columns and the corresponding output functionals. -/
theorem common_columns_table (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16)
    (hn : n ≤ degreeLower d) :
    ∃ (x : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  obtain ⟨x, D, h⟩ := top_columns hd h16
  let e : Fin n ↪ Fin (degreeLower d) := Fin.castLEEmb hn
  refine ⟨x ∘ e, D ∘ e, ?_⟩
  intro i j k
  simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)

theorem common_table (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16)
    (hn : n ≤ degreeLower d) : Common L n := by
  obtain ⟨x, D, h⟩ := common_columns_table hd h16 hn
  exact maps_of_columns x D h

#print axioms Common.ordinary
#print axioms Ordinary.columns
#print axioms common_columns_table
#print axioms common_table

end BinarySubrank
