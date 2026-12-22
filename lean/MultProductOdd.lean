import MultProductSupport

/-!
# Maximum diagonals when all degrees are odd

The three columns of a diagonal entry meet on the same component.
If all degrees are odd and the upper bound is attained, none of
these columns can be nonzero on another component. Counting the
columns assigned to each component then gives equality in each field.
-/

namespace MultProduct.Diagonal

open Finset Module TraceSubrank

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
  {φ : ∀ i, L i →ₗ[K] K} {J : Type} [Fintype J] [DecidableEq J]
  {A : Finset ι} {x y z : J → ∀ i, L i}

/-- Two odd-degree components in a single column must coincide. -/
theorem unique_odd (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (a : J) {i j : ι} (hi : i ∈ A) (hj : j ∈ A)
    (hoi : Odd (finrank K (L i))) (hoj : Odd (finrank K (L j)))
    (hxi : x a i ≠ 0) (hxj : x a j ≠ 0) : i = j := by
  classical
  exact card_le_one.mp (h.odd_support hφ ht a)
    i (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hxi⟩,hoi⟩)
    j (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hxj⟩,hoj⟩)

/-- Restrict the support statements to A. The columns outside A
are arbitrary and do not enter the form. -/
theorem same_factor (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (ho : ∀ i ∈ A, Odd (finrank K (L i))) (a : J) :
    ∃ i ∈ A, ∀ j ∈ A, (x a j ≠ 0 ↔ i = j) ∧
      (y a j ≠ 0 ↔ i = j) ∧ (z a j ≠ 0 ↔ i = j) := by
  obtain ⟨i, hi, hx, hy, hz⟩ := h.common a
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact ⟨⟨h.unique_odd hφ ht a hi hj (ho i hi) (ho j hj) hx, fun e => e ▸ hx⟩,
    ⟨h.swap12.unique_odd hφ ht a hi hj (ho i hi) (ho j hj) hy, fun e => e ▸ hy⟩,
    ⟨h.swap23.swap12.unique_odd hφ ht a hi hj (ho i hi) (ho j hj) hz, fun e => e ▸ hz⟩⟩

variable [DecidableEq ι]

omit [∀ i, FiniteDimensional K (L i)] [Fintype J] [DecidableEq ι] in
/-- If the first columns are each supported on one factor, a fiber
of their assignment gives a diagonal using the original columns. -/
theorem fiber (h : MultProduct.Diagonal K L φ A x y z)
    (f : J → ι) (hf : ∀ a, ∀ j ∈ A, x a j ≠ 0 → f a = j) {i : ι} (hi : i ∈ A) :
    MultProduct.Diagonal K L φ {i}
      (fun a : {a // f a = i} => x a) (fun b => y b) (fun c => z c) := by
  intro a b c
  have he := h a b c
  rw [form, sum_eq_single_of_mem i hi] at he
  · simpa only [form, sum_singleton, Subtype.val_inj] using he
  · intro j hj hji
    have hx : x a j = 0 := by
      by_contra hn
      exact hji ((hf a j hj hn).symm.trans a.property)
    rw [hx, zero_mul, zero_mul, map_zero]

/-- If one list has this support pattern, each fiber attains its own
upper bound, even without a parity hypothesis on the degrees. -/
theorem fiber_size (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (f : J → ι) (ha : ∀ a, f a ∈ A) (hf : ∀ a, ∀ j ∈ A, x a j ≠ 0 → f a = j) :
    ∀ i ∈ A, Fintype.card {a // f a = i} = (finrank K (L i) + 1) / 2 := by
  have hb (i : ι) (hi : i ∈ A) :
      Fintype.card {a // f a = i} ≤ (finrank K (L i) + 1) / 2 := by
    have hφi : ∀ j ∈ ({i} : Finset ι), φ j ≠ 0 := by
      intro j hj
      rw [mem_singleton.mp hj]
      exact hφ i hi
    have hu := upper K L φ {i} hφi {a // f a = i} _ _ _ (h.fiber f hf hi)
    simpa only [capacity, sum_singleton] using hu
  have hsum : ∑ i ∈ A, Fintype.card {a // f a = i} = Fintype.card J := by
    have hm : ((univ : Finset J) : Set J).MapsTo f A := fun a _ => ha a
    simpa only [Fintype.card_subtype, card_univ] using (card_eq_sum_card_fiberwise hm).symm
  intro i hi
  by_contra hn
  have hlt := sum_lt_sum hb ⟨i, hi, lt_of_le_of_ne (hb i hi) hn⟩
  exact (hsum.trans ht).not_lt hlt

/-- The assignment records the common factor of every triple.
For each field its fiber has the stated size and its actual restricted
columns satisfy the full diagonal identity on that field. -/
theorem all_odd (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A)
    (ho : ∀ i ∈ A, Odd (finrank K (L i))) :
    ∃ f : J → ι,
      (∀ a, f a ∈ A ∧ ∀ j ∈ A, (x a j ≠ 0 ↔ f a = j) ∧
        (y a j ≠ 0 ↔ f a = j) ∧ (z a j ≠ 0 ↔ f a = j)) ∧
      ∀ i ∈ A, Fintype.card {a // f a = i} = (finrank K (L i) + 1) / 2 ∧
        ∀ a b c : {a // f a = i},
          φ i (x a i * y b i * z c i) = if a = b ∧ b = c then 1 else 0 := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (h.same_factor hφ ht ho)
  have hx : ∀ a, ∀ j ∈ A, x a j ≠ 0 → f a = j :=
    fun a j hj => ((hf a).2 j hj).1.mp
  refine ⟨f, hf, ?_⟩
  intro i hi
  refine ⟨h.fiber_size hφ ht f (fun a => (hf a).1) hx i hi, ?_⟩
  intro a b c
  simpa only [form, sum_singleton] using h.fiber f hx hi a b c

#print axioms unique_odd
#print axioms same_factor
#print axioms fiber
#print axioms fiber_size
#print axioms all_odd

end MultProduct.Diagonal
