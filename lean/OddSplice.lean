import MixedRanks

/-!
# Appending one entry to a diagonal on a smaller product

The indices outside B have both inputs supported on U within A.
There are too many indices in B to give a diagonal on A \ U. A nonzero
entry on U, with its three indices in B, can therefore be normalized
and appended to the columns outside B. Correct the old third columns
to make the new input pair vanish on them.
-/

namespace MultProduct.Diagonal

open Finset TraceSubrank Submodule

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] {φ : ∀ i, L i →ₗ[K] K}
  {J : Type} {A U : Finset ι} {x y z : J → ∀ i, L i}

/-- If the restriction to B vanished on U, the other factors would
carry a diagonal strictly larger than their upper bound. -/
theorem nonzero_on_subset [DecidableEq J] [DecidableEq ι] [∀ i, FiniteDimensional K (L i)]
    (h : MultProduct.Diagonal K L φ A x y z) (hφ : ∀ i ∈ A, φ i ≠ 0)
    (hU : U ⊆ A) (B : Finset J) (hB : capacity K L (A \ U) < B.card) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, form K L φ U (x a) (y b) (z c) ≠ 0 := by
  by_contra! hz
  have hd : MultProduct.Diagonal K L φ (A \ U)
      (fun a : B => x a) (fun b : B => y b) (fun c : B => z c) := by
    intro a b c
    have he : form K L φ (A \ U) (x a) (y b) (z c) +
        form K L φ U (x a) (y b) (z c) = form K L φ A (x a) (y b) (z c) :=
      sum_sdiff hU
    rw [hz a a.property b b.property c c.property, add_zero, h] at he
    simpa only [Subtype.val_inj] using he
  have hle := MultProduct.upper K L φ (A \ U)
    (fun i hi => hφ i (mem_sdiff.mp hi).1) B _ _ _ hd
  rw [Fintype.card_coe] at hle
  exact hB.not_ge hle

private theorem scale_first (φ : ∀ i, L i →ₗ[K] K) (U : Finset ι)
    (r : K) (u v w : ∀ i, L i) :
    form K L φ U (r • u) v w = r * form K L φ U u v w := by
  simp only [form, Pi.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul, mul_sum]

/-- Retain the columns at the old indices and use none for the new
index. The three new columns may come from different indices in B. -/
theorem append_entry [Fintype J] [DecidableEq J] [DecidableEq ι]
    (h : MultProduct.Diagonal K L φ A x y z) (hU : U ⊆ A) (B : Finset J)
    (hs : ∀ j, j ∉ B → ∀ i ∈ A \ U, x j i = 0 ∧ y j i = 0)
    {a b c : J} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : form K L φ U (x a) (y b) (z c) ≠ 0) :
    ∃ x' y' z' : Option ↥Bᶜ → ∀ i, L i, MultProduct.Diagonal K L φ U x' y' z' ∧
      ∀ k, z' k ∈ span K (Set.range z) := by
  have retain (i j k : J) (ho : i ∉ B ∨ j ∉ B) :
      form K L φ U (x i) (y j) (z k) = if i = j ∧ j = k then 1 else 0 := by
    rw [← h]
    apply sum_subset hU
    intro t ht hu
    have ht' := mem_sdiff.mpr ⟨ht, hu⟩
    rcases ho with hi | hj
    · simp [(hs i hi t ht').1]
    · simp [(hs j hj t ht').2]
  have old (i : ↥Bᶜ) : (i : J) ∉ B := mem_compl.mp i.property
  have diff {j : J} (hj : j ∈ B) (i : ↥Bᶜ) : j ≠ (i : J) :=
    fun he => old i (he ▸ hj)
  let v := form K L φ U (x a) (y b) (z c)
  let w (t : J) := z t - (form K L φ U (x a) (y b) (z t) / v) • z c
  have hw (i j t : J) :
      form K L φ U (x i) (y j) (w t) =
        form K L φ U (x i) (y j) (z t) -
          (form K L φ U (x a) (y b) (z t) / v) * form K L φ U (x i) (y j) (z c) := by
    simp only [w,form, Pi.sub_apply, Pi.smul_apply, mul_sub, mul_smul_comm, map_sub,
      map_smul, smul_eq_mul, sum_sub_distrib, mul_sum]
  refine ⟨fun i => i.elim (v⁻¹ • x a) (fun t => x t),
    fun j => j.elim (y b) (fun t => y t),
    fun k => k.elim (z c) (fun t => w t), ?_, ?_⟩
  case refine_2 =>
    have hm (j : J) : z j ∈ span K (Set.range z) := subset_span (Set.mem_range_self j)
    intro k
    cases k with
    | none => exact hm c
    | some k => exact sub_mem (hm k) (Submodule.smul_mem _ _ (hm c))
  intro i j k
  cases i <;> cases j <;> cases k <;> simp only [Option.elim]
  · rw [scale_first, inv_mul_cancel₀ hn]
    simp
  · rename_i k
    rw [scale_first, hw, show form K L φ U (x a) (y b) (z c) = v from rfl,
      div_mul_cancel₀ _ (show v ≠ 0 from hn),sub_self,mul_zero]
    simp
  · rename_i j
    rw [scale_first, retain a j c (.inr (old j))]
    simp [diff ha j]
  · rename_i j k
    rw [scale_first, hw, retain a j k (.inr (old j)), retain a j c (.inr (old j))]
    simp [diff ha j]
  · rename_i i
    rw [retain i b c (.inl (old i))]
    simp [(diff hb i).symm]
  · rename_i i k
    rw [hw, retain i b k (.inl (old i)), retain i b c (.inl (old i))]
    simp [(diff hb i).symm]
  · rename_i i j
    rw [retain i j c (.inl (old i))]
    simp [(diff hc j).symm]
  · rename_i i j k
    rw [hw, retain i j k (.inl (old i)), retain i j c (.inl (old i))]
    simp [(diff hc j).symm]

/-- A full diagonal restricts to one of the required size on U after
one normalized triple is appended to the retained columns. -/
theorem splice [Fintype J] [DecidableEq J] [DecidableEq ι] [∀ i, FiniteDimensional K (L i)]
    (h : MultProduct.Diagonal K L φ A x y z) (hφ : ∀ i ∈ A, φ i ≠ 0)
    (hU : U ⊆ A) (B : Finset J) (hB : B.card = capacity K L (A \ U) + 1)
    (ht : Fintype.card J = capacity K L A)
    (hs : ∀ j, j ∉ B → ∀ i ∈ A \ U, x j i = 0 ∧ y j i = 0) :
    ∃ x' y' z' : Fin (capacity K L U) → ∀ i, L i, MultProduct.Diagonal K L φ U x' y' z' ∧
      ∀ k, z' k ∈ span K (Set.range z) := by
  obtain ⟨a, ha, b, hb, c, hc, hn⟩ := h.nonzero_on_subset hφ hU B (by omega)
  obtain ⟨x', y', z', hd, hz⟩ := h.append_entry hU B hs ha hb hc hn
  have hcard : Fintype.card (Option ↥Bᶜ) = capacity K L U := by
    have he : capacity K L (A \ U) + capacity K L U = capacity K L A := sum_sdiff hU
    have := B.card_add_card_compl
    rw [Fintype.card_option, Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨x' ∘ e, y' ∘ e, z' ∘ e, ?_, fun k => hz (e k)⟩
  intro i j k
  simpa only [Function.comp_apply, e.apply_eq_iff_eq] using hd (e i) (e j) (e k)

#print axioms nonzero_on_subset
#print axioms append_entry
#print axioms splice

end MultProduct.Diagonal
