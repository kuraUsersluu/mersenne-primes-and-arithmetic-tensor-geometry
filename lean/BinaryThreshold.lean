import BinaryUpper
import BinaryWitness
import MultBinary

/-!
# Sharp binary threshold for the two smallest possible degrees

In degree 2n a diagonal of size n exists precisely for n ≤ 5.
In that range a single encoding suffices. Starting with six products,
even two independent encodings require degree at least 2n + 1.
-/

namespace BinarySubrank

open Module OddMultiplication

variable {L : Type} [Field L] [Algebra (ZMod 2) L] [CharP L 2]
  [FiniteDimensional (ZMod 2) L]

theorem common_at_bound {n : ℕ} (hn : 1 ≤ n) (hd : finrank (ZMod 2) L = 2*n)
    (hs : n ≤ 5) :
    ∃ (x : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  by_cases h5 : n = 5
  · subst n
    exact degree_ten_common hd
  by_cases h4 : n = 4
  · subst n
    exact degree_eight_common hd
  cases n with
  | zero => omega
  | succ m =>
    let e : Fin (m+1) ≃ Option (Fin m) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_fin])).symm
    obtain ⟨ξ⟩ : Nonempty (Fin m ↪ ZMod 2) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,ZMod.card]; omega)
    obtain ⟨B⟩ := power_basis (Field.exists_primitive_element_of_finite_bot (ZMod 2) L)
    obtain ⟨x,D,h⟩ := lower B (by omega) ξ
    refine ⟨x ∘ e,D ∘ e,?_⟩
    intro i j k
    simpa only [Function.comp_apply,e.injective.eq_iff] using h (e i) (e j) (e k)

theorem even_iff {n : ℕ} (hn : 1 ≤ n) (hd : finrank (ZMod 2) L = 2*n) :
    (∃ (x y : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ n ≤ 5 := by
  constructor
  · rintro ⟨x,y,D,h⟩
    by_contra! h6
    have := even_upper (by omega) hd x y D h
    omega
  · intro hs
    obtain ⟨x,D,h⟩ := common_at_bound hn hd hs
    exact ⟨x,x,D,h⟩

theorem even_common_iff {n : ℕ} (hn : 1 ≤ n) (hd : finrank (ZMod 2) L = 2*n) :
    (∃ (F : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (G : L →ₗ[ZMod 2] (Fin n → ZMod 2)),
      ∀ u v, G (F u * F v) = u * v) ↔ n ≤ 5 := by
  constructor
  · rintro ⟨F,G,h⟩
    by_contra! h6
    have := even_maps_upper (by omega) hd F F G h
    omega
  · intro hs
    obtain ⟨x,D,h⟩ := common_at_bound hn hd hs
    exact maps_of_columns x D h

/-- In every degree, six or more binary products require a loss of
at least two degrees relative to the elementary dimension bound. -/
theorem minimum_degree {n : ℕ} (hn : 6 ≤ n)
    (x y : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) :
    2*n + 1 ≤ finrank (ZMod 2) L := by
  cases n with
  | zero => omega
  | succ m =>
    let e : Option (Fin m) ≃ Fin (m+1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_fin])
    have he : Attains (ZMod 2) L m := by
      refine ⟨x ∘ e,y ∘ e,D ∘ e,?_⟩
      intro i j k
      simpa only [Function.comp_apply,e.injective.eq_iff] using h (e i) (e j) (e k)
    have hu := upper he
    by_cases ho : finrank (ZMod 2) L = 2*m+1
    · obtain ⟨ξ⟩ := ((equality ho).mp he).2
      have hc := Fintype.card_le_of_embedding ξ
      rw [Fintype.card_fin,ZMod.card] at hc
      omega
    by_contra hlt
    exact no_diagonal (by omega) (by omega) he

theorem binary_even_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ (x y : Fin n → GaloisField 2 (2*n))
      (D : Fin n → GaloisField 2 (2*n) →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔ n ≤ 5 :=
  even_iff hn (GaloisField.finrank 2 (by omega))

#print axioms common_at_bound
#print axioms even_iff
#print axioms even_common_iff
#print axioms minimum_degree
#print axioms binary_even_iff

end BinarySubrank
