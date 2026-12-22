import CubicColumns

/-!
# The common term in the products T uᵢ

Associativity eliminates the middle column from a triple product. Reading
the coefficients of the two other columns produces the same element R
for every index. The coefficient of T determines the symmetric sums.
-/

namespace ProjectedCubic

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  {T : L} {u : I → L} {A : I → I → K}

/-- The projected product identities, required only for distinct indices. -/
def Products (T : L) (u : I → L) (A : I → I → K) : Prop :=
  ∀ i j, i ≠ j → u i * u j = A i j • u i + A j i • u j + T

theorem associativity (hp : Products T u A)
    (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    T * u k - T * u i =
      (A k j * A k i - A i j * A k i - A j i * A k j) • u k +
      (A j k * A i j + A k j * A i k - A i j * A i k) • u i +
      (A j k + A k j - A i j - A j i) • T := by
  have h₁ := hp i j hij
  have h₂ := hp j k hjk
  have h₃ := hp i k hik
  simp only [Algebra.smul_def, map_mul, map_sub, map_add] at h₁ h₂ h₃ ⊢
  linear_combination
    (algebraMap K L (A j k) - u k) * h₁ +
    (u i - algebraMap K L (A j i)) * h₂ +
    (algebraMap K L (A k j) - algebraMap K L (A i j)) * h₃

variable [Fintype I]

/-- The coefficient of uᵢ in bᵢ - bⱼ is independent of j ≠ i.
The coefficient of T is read by one fixed functional. -/
theorem differences (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (b : I → L)
    (hb : ∀ i k, i ≠ k → ∃ p q r : K, b k - b i = p • u k + q • u i + r • T) :
    ∃ (R : L) (α β : I → K), ∀ i, b i = R + α i • u i + β i • T := by
  obtain ⟨t, ht, _, htu⟩ := read_T hi
  obtain ⟨d, hd, hdt, _, hdu⟩ := read_columns hi
  choose e he _ using fun i => third hn i i
  let α (i : I) := d i (b i) - d i (b (e i))
  let β (i : I) := t (b i)
  have off (i j : I) (hij : i ≠ j) : d i (b j) = d i (b (e i)) := by
    by_cases h : e i = j
    · rw [h]
    obtain ⟨p, q, r, h'⟩ := hb (e i) j h
    have hv := congrArg (d i) h'
    rw [map_sub, map_add, map_add, map_smul, map_smul, map_smul,
      hdu i j hij, hdu i (e i) (he i), hdt] at hv
    exact sub_eq_zero.mp (by simpa using hv)
  have step (i k : I) (hik : i ≠ k) :
      b k - b i = α k • u k + (-α i) • u i + (β k - β i) • T := by
    obtain ⟨p, q, r, h⟩ := hb i k hik
    have hp := congrArg (d k) h
    have hq := congrArg (d i) h
    have hr := congrArg t h
    have hp' : α k = p := by
      simpa [α, hd, hdu k i hik.symm, hdt, off k i hik.symm] using hp
    have hq' : -α i = q := by
      simpa [α, hd, hdu i k hik, hdt, off i k hik] using hq
    have hr' : β k - β i = r := by
      simpa [β, ht, htu] using hr
    rwa [hp', hq', hr']
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  refine ⟨b a - α a • u a - β a • T, α, β, fun i => ?_⟩
  by_cases hai : a = i
  · subst i
    ring
  have h := step a i hai
  rw [neg_smul, sub_smul (β i) (β a) T] at h
  linear_combination h

/-- Linear formulas for all T uᵢ and the common symmetric coefficient γ. -/
theorem linear_products (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (family T u)) (hp : Products T u A) :
    ∃ (R : L) (α β : I → K) (γ : K),
      (∀ i, T * u i = R + α i • u i + β i • T) ∧
      ∀ i j, i ≠ j → A i j + A j i = γ + β i + β j := by
  obtain ⟨R, α, β, h⟩ := differences hn hi (fun i => T * u i) (by
    intro i k hik
    obtain ⟨j, hij, hjk⟩ := third hn i k
    exact ⟨_, _, _, associativity hp i j k hij hjk hik⟩)
  obtain ⟨t, ht, _, htu⟩ := read_T hi
  let f (i j : I) := A i j + A j i - β i - β j
  have hs (i j : I) : f i j = f j i := by unfold f; ring
  have he (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : f i j = f j k := by
    have hv := associativity hp i j k hij hjk hik
    rw [h k, h i] at hv
    have hw := congrArg t hv
    simp only [map_add, map_sub, map_smul, htu, ht, smul_eq_mul, mul_one] at hw
    unfold f
    linear_combination hw
  obtain ⟨γ, hγ⟩ := edge_constant hn f hs he
  refine ⟨R, α, β, γ, h, fun i j hij => ?_⟩
  have hv := hγ i j hij
  unfold f at hv
  linear_combination hv

#print axioms associativity
#print axioms differences
#print axioms linear_products

end ProjectedCubic
