import TraceInterpolation
import TraceUpper

/-!
# The subrank of a product of trace forms

Diagonal states all entries of a restriction, with three independent
lists. At the maximum, equal lists in the first two factors suffice.
The empty product has capacity zero.
-/

namespace TraceSubrank

open Module Finset
variable (K : Type) [Field K] [CharZero K] {ι : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]

theorem lower (A : Finset ι) : ∃ x z : Fin (capacity K L A) → ∀ i, L i,
    Diagonal K L A x x z := by
  classical
  choose u v h using fun i : ι => field_lower K (L i)
  let J := Σ i : A, Fin ((finrank K (L i) + 1) / 2)
  have hc : Fintype.card J = capacity K L A := by
    simp only [J, Fintype.card_sigma, Fintype.card_fin]
    exact sum_coe_sort A (fun i => (finrank K (L i) + 1) / 2)
  let x (j : J) : ∀ i, L i := Pi.single j.1.val (u _ j.2)
  let z (j : J) : ∀ i, L i := Pi.single j.1.val (v _ j.2)
  have hx (i : A) (j : Fin ((finrank K (L i) + 1) / 2)) :
      x ⟨i,j⟩ i = u i j := Pi.single_eq_same _ _
  have hz (i : A) (j : Fin ((finrank K (L i) + 1) / 2)) :
      z ⟨i,j⟩ i = v i j := Pi.single_eq_same _ _
  have h₀ (i : A) (j : Fin ((finrank K (L i) + 1) / 2)) {q : ι} (hne : q ≠ i) :
      x ⟨i,j⟩ q = 0 := Pi.single_eq_of_ne hne _
  have h₁ (i : A) (j : Fin ((finrank K (L i) + 1) / 2)) {q : ι} (hne : q ≠ i) :
      z ⟨i,j⟩ q = 0 := Pi.single_eq_of_ne hne _
  have hD : Diagonal K L A x x z := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
    rw [traceSum, sum_eq_single_of_mem (i : ι) i.property]
    · rw [hx]
      by_cases hij : i = j
      · subst j
        rw [hx]
        by_cases hik : i = k
        · subst k
          rw [hz, h]
          have hpair (a b : Fin ((finrank K (L i) + 1) / 2)) :
              (⟨i,a⟩ : J) = ⟨i,b⟩ ↔ a = b := by
            constructor
            · exact fun e => eq_of_heq (Sigma.mk.inj e).2
            · exact fun e => by rw [e]
          exact if_congr (and_congr (hpair a b).symm (hpair b c).symm) rfl rfl
        · rw [h₁ _ _ (fun e => hik (Subtype.ext e))]
          rw [mul_zero, map_zero, if_neg (fun e => hik (congrArg Sigma.fst e.2))]
      · rw [h₀ _ _ (fun e => hij (Subtype.ext e))]
        rw [mul_zero, zero_mul, map_zero, if_neg (fun e => hij (congrArg Sigma.fst e.1))]
    · intro q _ hq
      rw [h₀ _ _ hq, zero_mul, zero_mul, map_zero]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨x ∘ e,z ∘ e,fun i j k => by simpa using hD (e i) (e j) (e k)⟩

/-- The sizes of the diagonals obtainable from the trilinear form are
exactly the integers up to the sum of the rounded half-degrees. -/
theorem subrank (A : Finset ι) (t : ℕ) :
    (∃ x y z : Fin t → ∀ i, L i, Diagonal K L A x y z) ↔
      t ≤ ∑ i ∈ A, (finrank K (L i) + 1) / 2 := by
  constructor
  · rintro ⟨x,y,z,h⟩
    simpa only [Fintype.card_fin, capacity] using upper K L A (Fin t) x y z h
  · intro ht
    obtain ⟨x,z,h⟩ := lower K L A
    let e := Fin.castLEEmb ht
    exact ⟨x ∘ e,x ∘ e,z ∘ e,fun i j k => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, h]
      exact if_congr (and_congr e.injective.eq_iff e.injective.eq_iff) rfl rfl⟩

#print axioms lower
#print axioms subrank

end TraceSubrank
