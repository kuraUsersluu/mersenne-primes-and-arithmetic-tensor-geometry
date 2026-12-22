import AnchorGrowthStable

/-!
# Three consecutive powers in the mixed products

Translate R + tR by the nonzero scalar t⁻¹u. The resulting space Q,
its first multiple tQ and its second multiple t²Q lie in U. Their sums
grow strictly at the first two steps, so the dimension upper bound on U
is attained. The third step adds at most one more dimension.
-/

namespace BinaryAnchor

open Module Submodule ProductSpaces

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] {n : ℕ} {t u : L}

omit [FiniteDimensional K L] in
private theorem anchor_three_terms (D A U : Submodule K L)
    (ha : A = span K {u, t * u, t * (t * u)})
    (hsub : (A * D).map (LinearMap.mulLeft K t⁻¹) ≤ U) :
    let f := LinearMap.mulLeft K t
    let Q := D.map (LinearMap.mulLeft K (t⁻¹ * u))
    let P := Q ⊔ Q.map f
    P ⊔ P.map f ≤ U := by
  intro f Q P
  have h0 : u ∈ A := by rw [ha]; exact subset_span (by simp)
  have h1 : t * u ∈ A := by rw [ha]; exact subset_span (by simp)
  have h2 : t * (t * u) ∈ A := by rw [ha]; exact subset_span (by simp)
  have hQ : Q ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine hsub ⟨u*x, mul_mem_mul h0 hx, ?_⟩
    exact (mul_assoc t⁻¹ u x).symm
  have hQ1 : Q.map f ≤ U := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine hsub ⟨(t*u)*x, mul_mem_mul h1 hx, ?_⟩
    change t⁻¹ * (t*u*x) = t * (t⁻¹*u*x)
    ac_rfl
  have hQ2 : (Q.map f).map f ≤ U := by
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine hsub ⟨(t*(t*u))*x, mul_mem_mul h2 hx, ?_⟩
    change t⁻¹ * (t*(t*u)*x) = t * (t * (t⁻¹*u*x))
    ac_rfl
  change (Q ⊔ Q.map f) ⊔ (Q ⊔ Q.map f).map f ≤ U
  rw [Submodule.map_sup]
  exact sup_le (sup_le hQ hQ1) (sup_le hQ1 hQ2)

private theorem anchor_two_steps (Q U : Submodule K L)
    (hd : finrank K L = 2 * n + 1) (ht : t ≠ 0)
    (ht4 : 4 ≤ finrank K (IntermediateField.adjoin K ({t} : Set L)))
    (hlo : n - 1 ≤ finrank K Q) (hhi : finrank K U ≤ n + 1)
    (hsub : let f := LinearMap.mulLeft K t
            let P := Q ⊔ Q.map f
            P ⊔ P.map f ≤ U) :
    finrank K Q = n - 1 ∧ finrank K U = n + 1 ∧
    finrank K ↥(U ⊔ U.map (LinearMap.mulLeft K t)) ≤ n + 2 := by
  let f := LinearMap.mulLeft K t
  let P := Q ⊔ Q.map f
  let T := P ⊔ P.map f
  change T ≤ U at hsub
  have hQP : Q ≤ P := le_sup_left
  have hPT : P ≤ T := le_sup_left
  have hT := (finrank_mono hsub).trans hhi
  have hP := (finrank_mono hPT).trans hT
  have h1 : finrank K Q < finrank K P :=
    anchor_strict_growth Q hd ht4 hlo ((finrank_mono hQP).trans hP)
  have h2 : finrank K P < finrank K T :=
    anchor_strict_growth P hd ht4 (by omega) hP
  have hTU := finrank_mono hsub
  refine ⟨by omega, by omega, ?_⟩
  have hPU : P ≤ U := hPT.trans hsub
  have hle : P.map f ≤ U ⊓ U.map f := by
    refine le_inf ?_ (Submodule.map_mono hPU)
    exact (show P.map f ≤ T from le_sup_right).trans hsub
  have hm := finrank_mono hle
  have hs := finrank_sup_add_finrank_inf_eq U (U.map f)
  have hp' : finrank K (P.map f) = finrank K P := translate_dim P ht
  have hu' : finrank K (U.map f) = finrank K U := translate_dim U ht
  change finrank K ↥(U ⊔ U.map f) ≤ n + 2
  omega

/-- The sum with the first multiple of U adds at most one dimension.
There is also a nonzero element of R whose multiple by t is still in R. -/
theorem anchor_growth (R A U : Submodule K L)
    (hn : 7 ≤ n) (hd : finrank K L = 2 * n + 1) (ht : t ≠ 0) (hu : u ≠ 0)
    (ha : A = span K {u, t * u, t * (t * u)})
    (ha4 : 4 ≤ finrank K ↥(A ⊔ A.map (LinearMap.mulLeft K t)))
    (hr : finrank K R = n - 3)
    (hr' : n - 1 ≤ finrank K ↥(R ⊔ R.map (LinearMap.mulLeft K t)))
    (hu' : finrank K U ≤ n + 1)
    (hsub : (A * (R ⊔ R.map (LinearMap.mulLeft K t))).map (LinearMap.mulLeft K t⁻¹) ≤ U) :
    finrank K U = n + 1 ∧ finrank K ↥(U ⊔ U.map (LinearMap.mulLeft K t)) ≤ n + 2 ∧
    ∃ w ∈ R, w ≠ 0 ∧ t * w ∈ R := by
  let f := LinearMap.mulLeft K t
  let D := R ⊔ R.map f
  let Q := D.map (LinearMap.mulLeft K (t⁻¹ * u))
  have hq : finrank K Q = finrank K D := translate_dim D (mul_ne_zero (inv_ne_zero ht) hu)
  have hlow : n - 1 ≤ finrank K Q := by rw [hq]; exact hr'
  have hd4 := degree_of_anchor_span A hu ha ha4
  obtain ⟨hQ, hU, hg⟩ := anchor_two_steps Q U hd ht hd4 hlow hu'
    (anchor_three_terms D A U ha hsub)
  refine ⟨hU, hg, ?_⟩
  have hs := shift_sum R R ht
  change finrank K D + finrank K ↥(R ⊓ R.comap f) = finrank K R + finrank K R at hs
  have hne : R ⊓ R.comap f ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hs
    omega
  obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, hw.1, hw0, hw.2⟩

#print axioms anchor_growth

end BinaryAnchor
