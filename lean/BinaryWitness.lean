import BinaryWitnessEight
import BinaryWitnessTen
import OddMultiplication

/-!
# Exact binary subranks in degrees eight and ten

In each case the dimension bound is attained with the same input map
in both slots. We give both a vector identity for these maps and the
ordinary subrank criterion with independent choices of input lists.
-/

namespace BinarySubrank

open Module Finset

section General

variable {K L : Type} [Field K] [Field L] [Algebra K L] {r : ℕ}

/-- Pass from the basis identities to the full multiplication identity. -/
theorem maps_of_columns (x : Fin r → L) (D : Fin r → L →ₗ[K] K)
    (h : ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0) :
    ∃ (F : (Fin r → K) →ₗ[K] L) (G : L →ₗ[K] (Fin r → K)),
      ∀ u v, G (F u * F v) = u * v := by
  refine ⟨Fintype.linearCombination K x, LinearMap.pi D, ?_⟩
  intro u v
  funext k
  change D k ((∑ i, u i • x i) * ∑ j, v j • x j) = u k * v k
  have hs (i : Fin r) :
      D k (x i * ∑ j, v j • x j) = if i = k then v k else 0 := by
    rw [mul_sum, map_sum, sum_eq_single k]
    · rw [mul_smul_comm, map_smul, h]
      by_cases hi : i = k <;> simp [hi]
    · intro j _ hj
      rw [mul_smul_comm, map_smul, h]
      simp [hj]
    · simp
  rw [sum_mul, map_sum, sum_eq_single k]
  · rw [smul_mul_assoc, map_smul, hs, if_pos rfl, smul_eq_mul]
  · intro i _ hi
    rw [smul_mul_assoc, map_smul, hs, if_neg hi, smul_zero]
  · simp

/-- A common input witness of size r and the dimension bound in degree 2r
determine every attainable size for ordinary multiplication. -/
theorem sizes_of_columns [FiniteDimensional K L] (hd : finrank K L = 2*r)
    (x : Fin r → L) (D : Fin r → L →ₗ[K] K)
    (h : ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0) (t : ℕ) :
    (∃ (a b : Fin t → L) (E : Fin t → L →ₗ[K] K),
      ∀ i j k, E k (a i * b j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ r := by
  constructor
  · rintro ⟨a, b, E, hE⟩
    cases t with
    | zero => exact Nat.zero_le _
    | succ n =>
      let e : Option (Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by
        rw [Fintype.card_option, Fintype.card_fin])
      have hw : OddMultiplication.Attains K L n := by
        refine ⟨a ∘ e, b ∘ e, E ∘ e, ?_⟩
        intro i j k
        simpa only [Function.comp_apply, e.injective.eq_iff] using hE (e i) (e j) (e k)
      have hb := OddMultiplication.upper hw
      omega
  · intro ht
    let e : Fin t ↪ Fin r := Fin.castLEEmb ht
    refine ⟨x ∘ e, x ∘ e, D ∘ e, ?_⟩
    intro i j k
    simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)

end General

variable {L : Type} [Field L] [CharP L 2] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

theorem degree_eight_maps (hd : finrank (ZMod 2) L = 8) :
    ∃ (F : (Fin 4 → ZMod 2) →ₗ[ZMod 2] L) (G : L →ₗ[ZMod 2] (Fin 4 → ZMod 2)),
      ∀ u v, G (F u * F v) = u * v := by
  obtain ⟨x, D, h⟩ := degree_eight_common hd
  exact maps_of_columns x D h

theorem degree_ten_maps (hd : finrank (ZMod 2) L = 10) :
    ∃ (F : (Fin 5 → ZMod 2) →ₗ[ZMod 2] L) (G : L →ₗ[ZMod 2] (Fin 5 → ZMod 2)),
      ∀ u v, G (F u * F v) = u * v := by
  obtain ⟨x, D, h⟩ := degree_ten_common hd
  exact maps_of_columns x D h

theorem degree_eight (hd : finrank (ZMod 2) L = 8) (t : ℕ) :
    (∃ (x y : Fin t → L) (D : Fin t → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ 4 := by
  obtain ⟨x, D, h⟩ := degree_eight_common hd
  exact sizes_of_columns hd x D h t

theorem degree_ten (hd : finrank (ZMod 2) L = 10) (t : ℕ) :
    (∃ (x y : Fin t → L) (D : Fin t → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ 5 := by
  obtain ⟨x, D, h⟩ := degree_ten_common hd
  exact sizes_of_columns hd x D h t

theorem binary_eight (t : ℕ) :
    (∃ (x y : Fin t → GaloisField 2 8)
      (D : Fin t → GaloisField 2 8 →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ 4 :=
  degree_eight (GaloisField.finrank 2 (by decide)) t

theorem binary_ten (t : ℕ) :
    (∃ (x y : Fin t → GaloisField 2 10)
      (D : Fin t → GaloisField 2 10 →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ t ≤ 5 :=
  degree_ten (GaloisField.finrank 2 (by decide)) t

#print axioms maps_of_columns
#print axioms sizes_of_columns
#print axioms degree_eight_maps
#print axioms degree_ten_maps
#print axioms degree_eight
#print axioms degree_ten
#print axioms binary_eight
#print axioms binary_ten

end BinarySubrank
