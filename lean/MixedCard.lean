import MixedRanks

/-!
# Counting columns by their projected rank

If the columns outside B vanish on S and every relation on S vanishes
on B, the projection has the same kernel as restriction of coefficients
to B. The dimension is therefore the number of elements of B.
-/

namespace MultProduct

open Finset Module TraceSubrank

variable {K : Type} [Field K] {ι J : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- The two kernel inclusions give an exact count, also for an empty B. -/
theorem dim_eq_card [Fintype J] [DecidableEq J] [∀ i, FiniteDimensional K (L i)]
    (x : J → ∀ i, L i) (S : Finset ι) (B : Finset J)
    (hv : ∀ j, j ∉ B → ∀ i ∈ S, x j i = 0)
    (hk : ∀ j ∈ B, ∀ a ∈ vanish K x S, a j = 0) :
    dim K x S = B.card := by
  let f := LinearMap.funLeft K K (fun j : B => (j : J))
  have hf : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro b
    refine ⟨fun j => if hj : j ∈ B then b ⟨j, hj⟩ else 0, ?_⟩
    funext j
    exact dif_pos j.property
  have he : LinearMap.ker f = vanish K x S := by
    ext a
    rw [LinearMap.mem_ker]
    constructor
    · intro ha
      apply (mem_vanish K x S a).mpr
      intro i hi
      change (∑ j, a j • x j) i = 0
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.smul_apply]
      by_cases hj : j ∈ B
      · have hz : a j = 0 := congrFun ha ⟨j, hj⟩
        rw [hz, zero_smul]
      · rw [hv j hj i hi, smul_zero]
    · intro ha
      exact funext fun j => hk j j.property a ha
  have h := f.finrank_range_add_finrank_ker
  rw [hf, he, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe,
    finrank_fintype_fun_eq_card] at h
  exact Nat.add_right_cancel ((dimension K x S).trans h.symm)

theorem dim_zero [Fintype J] [DecidableEq J] [∀ i, FiniteDimensional K (L i)]
    (x : J → ∀ i, L i) (S : Finset ι) (hz : ∀ j, ∀ i ∈ S, x j i = 0) :
    dim K x S = 0 := by
  exact dim_eq_card (K := K) x S ∅ (fun j _ => hz j)
    (fun j hj => (notMem_empty j hj).elim)

/-- A lower bound by the capacity on any nonempty set forces some
column to be nonzero there. -/
theorem dim_pos [Fintype J] [DecidableEq J] [∀ i, FiniteDimensional K (L i)]
    (x : J → ∀ i, L i) (S : Finset ι) (h : capacity K L S ≤ dim K x S)
    (hne : S.Nonempty) : ∃ j, ∃ i ∈ S, x j i ≠ 0 := by
  by_contra! hz
  have hp : 0 < capacity K L S := by
    apply Finset.sum_pos _ hne
    intro i _
    have hd : 0 < finrank K (L i) := Module.finrank_pos
    exact Nat.div_pos (by omega) (by decide)
  exact (hp.trans_le h).ne' (dim_zero x S hz)

#print axioms dim_eq_card
#print axioms dim_zero
#print axioms dim_pos

end MultProduct
