import MultProduct
import OddInterpolation

/-!
# Combining diagonals for multiplication

Extend each input by zero and compose each output functional with the
corresponding projection. The local sizes add. Projective interpolation
on each simple extension supplies the rounded half-degree whenever the
ground field has enough points. The same points may be used on different
factors.
-/

namespace MultProduct

open Module

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

section Sum

variable {J : ι → Type} [∀ i, DecidableEq (J i)]
  {x y : ∀ i, J i → L i} {D : ∀ i, J i → Dual K (L i)}

/-- The original local lists give a diagonal on their disjoint union. -/
theorem output_sigma [DecidableEq ι]
    (h : ∀ i a b c, D i c (x i a * y i b) = if a = b ∧ b = c then 1 else 0) :
    ∀ a b c : Σ i, J i,
      ((D c.1 c.2).comp (LinearMap.proj (φ := L) c.1))
        (Pi.single a.1 (x a.1 a.2) * Pi.single b.1 (y b.1 b.2)) =
          if a = b ∧ b = c then 1 else 0 := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
  change D k c (Pi.single i (x i a) k * Pi.single j (y j b) k) = _
  by_cases hkj : k = j
  · subst k
    rw [Pi.single_eq_same]
    by_cases hji : j = i
    · subst j
      rw [Pi.single_eq_same, h]
      have he (a b : J i) : (⟨i,a⟩ : Σ i, J i) = ⟨i,b⟩ ↔ a = b := by
        constructor
        · exact fun e => eq_of_heq (Sigma.mk.inj e).2
        · exact fun e => by rw [e]
      exact if_congr (and_congr (he a b).symm (he b c).symm) rfl rfl
    · rw [Pi.single_eq_of_ne hji, zero_mul, map_zero,
        if_neg (fun e => hji (congrArg Sigma.fst e.1.symm))]
  · rw [Pi.single_eq_of_ne hkj, mul_zero, map_zero,
      if_neg (fun e => hkj (congrArg Sigma.fst e.2.symm))]

/-- Any finite family of diagonals gives one of size equal to the sum
of their sizes. The input lists can be different in every factor. -/
theorem output_sum [Fintype ι] [∀ i, Fintype (J i)]
    (h : ∀ i a b c, D i c (x i a * y i b) = if a = b ∧ b = c then 1 else 0) :
    ∃ (u v : Fin (∑ i, Fintype.card (J i)) → ∀ i, L i)
      (E : Fin (∑ i, Fintype.card (J i)) → Dual K (∀ i, L i)),
      ∀ a b c, E c (u a * v b) = if a = b ∧ b = c then 1 else 0 := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_sigma (α := J))).symm
  refine ⟨fun a => Pi.single (e a).1 (x _ (e a).2),
    fun b => Pi.single (e b).1 (y _ (e b).2),
    fun c => (D _ (e c).2).comp (LinearMap.proj (e c).1), ?_⟩
  intro a b c
  simpa only [e.injective.eq_iff] using output_sigma h (e a) (e b) (e c)

end Sum

variable [Fintype ι] [∀ i, FiniteDimensional K (L i)]

/-- Interpolation uses one point at infinity in every factor, in both
even and odd degree. The same list suffices in the two input slots. -/
theorem output_lower
    (hs : ∀ i, ∃ θ : L i, IntermediateField.adjoin K ({θ} : Set (L i)) = ⊤)
    (hp : ∀ i, Nonempty (Fin ((finrank K (L i) + 1) / 2 - 1) ↪ K)) :
    ∃ (x : Fin (∑ i, (finrank K (L i) + 1) / 2) → ∀ i, L i)
      (D : Fin (∑ i, (finrank K (L i) + 1) / 2) → Dual K (∀ i, L i)),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  classical
  let J (i : ι) := Option (Fin ((finrank K (L i) + 1) / 2 - 1))
  have hd (i : ι) : 0 < finrank K (L i) := Module.finrank_pos
  have local_diag (i : ι) : ∃ (x : J i → L i) (D : J i → Dual K (L i)),
      ∀ a b c, D c (x a * x b) = if a = b ∧ b = c then 1 else 0 := by
    obtain ⟨B⟩ := OddMultiplication.power_basis (hs i)
    obtain ⟨ξ⟩ := hp i
    exact OddMultiplication.lower B (by have := hd i; omega) ξ
  choose x D h using local_diag
  have hc : Fintype.card (Σ i, J i) = ∑ i, (finrank K (L i) + 1) / 2 := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold J
    rw [Fintype.card_option, Fintype.card_fin]
    have := hd i
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun a => Pi.single (e a).1 (x _ (e a).2),
    fun c => (D _ (e c).2).comp (LinearMap.proj (e c).1), ?_⟩
  intro a b c
  simpa only [e.injective.eq_iff] using output_sigma h (e a) (e b) (e c)

/-- All attainable sizes, including zero, under the interpolation hypotheses. -/
theorem output_subrank
    (hs : ∀ i, ∃ θ : L i, IntermediateField.adjoin K ({θ} : Set (L i)) = ⊤)
    (hp : ∀ i, Nonempty (Fin ((finrank K (L i) + 1) / 2 - 1) ↪ K)) (t : ℕ) :
    (∃ (x y : Fin t → ∀ i, L i) (D : Fin t → Dual K (∀ i, L i)),
      ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔
      t ≤ ∑ i, (finrank K (L i) + 1) / 2 := by
  constructor
  · rintro ⟨x,y,D,h⟩
    simpa only [Fintype.card_fin] using output_upper h
  · intro ht
    obtain ⟨x,D,h⟩ := output_lower hs hp
    let e := Fin.castLEEmb ht
    refine ⟨x ∘ e, x ∘ e, D ∘ e, ?_⟩
    intro i j k
    simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)

#print axioms output_sigma
#print axioms output_sum
#print axioms output_lower
#print axioms output_subrank

end MultProduct
