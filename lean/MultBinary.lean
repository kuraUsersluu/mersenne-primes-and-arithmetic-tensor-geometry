import OddEquality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Multiplication in extensions of a finite field

Over a ground field of size q, projective interpolation gives up to q + 1
entries, subject to the dimension bound. In degree 2q + 3 the dimension
bound allows one more entry. The odd-degree criterion excludes it.
-/

namespace OddMultiplication

open Module

/-- The exact sizes of diagonals in degrees at most 2q + 3 over a field
of size q. This includes every extension of the binary field of degree
at most seven. -/
theorem small_degree_subrank {K L : Type} [Field K] [Fintype K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : finrank K L ≤ 2 * Fintype.card K + 3) (t : ℕ) :
    (∃ (x y : Fin t → L) (D : Fin t → Dual K L),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔
      t ≤ min ((finrank K L + 1) / 2) (Fintype.card K + 1) := by
  cases t with
  | zero =>
    exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨0,0,0,fun i => Fin.elim0 i⟩⟩
  | succ n =>
    let e : Option (Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_option, Fintype.card_fin])
    constructor
    · rintro ⟨x,y,D,h⟩
      have he : Attains K L n := by
        refine ⟨x ∘ e, y ∘ e, D ∘ e, ?_⟩
        intro i j k
        simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)
      have hu := upper he
      refine le_min (by omega) ?_
      by_contra hn
      have hodd : finrank K L = 2 * n + 1 := by omega
      obtain ⟨ξ⟩ := ((equality hodd).mp he).2
      have hξ := Fintype.card_le_of_embedding ξ
      rw [Fintype.card_fin] at hξ
      omega
    · intro ht
      obtain ⟨htd,htq⟩ := le_min_iff.mp ht
      obtain ⟨ξ⟩ : Nonempty (Fin n ↪ K) :=
        Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
      obtain ⟨B⟩ := power_basis (Field.exists_primitive_element_of_finite_bot K L)
      obtain ⟨x,D,h⟩ := lower B (by omega) ξ
      refine ⟨x ∘ e.symm, x ∘ e.symm, D ∘ e.symm, ?_⟩
      intro i j k
      simpa only [Function.comp_apply, e.symm.injective.eq_iff]
        using h (e.symm i) (e.symm j) (e.symm k)

/-- Degree five over the binary field attains the dimension bound. -/
theorem binary_five (t : ℕ) :
    (∃ (x y : Fin t → GaloisField 2 5)
      (D : Fin t → Dual (ZMod 2) (GaloisField 2 5)),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ 3 := by
  have hd : finrank (ZMod 2) (GaloisField 2 5) = 5 := GaloisField.finrank 2 (by decide)
  have h := small_degree_subrank (K := ZMod 2) (L := GaloisField 2 5)
    (by rw [hd, ZMod.card]; decide) t
  rw [hd, ZMod.card] at h
  exact h

/-- Degree seven over the binary field falls one short of the dimension bound. -/
theorem binary_seven (t : ℕ) :
    (∃ (x y : Fin t → GaloisField 2 7)
      (D : Fin t → Dual (ZMod 2) (GaloisField 2 7)),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ 3 := by
  have hd : finrank (ZMod 2) (GaloisField 2 7) = 7 := GaloisField.finrank 2 (by decide)
  have h := small_degree_subrank (K := ZMod 2) (L := GaloisField 2 7)
    (by rw [hd, ZMod.card]) t
  rw [hd, ZMod.card] at h
  exact h

#print axioms small_degree_subrank
#print axioms binary_five
#print axioms binary_seven

end OddMultiplication
