import MixedHereditary
import OddUnitsFactor

/-!
# Products admitting no split at the upper bound

Equality of a projected rank on a proper nonempty set would split
the product into two attaining products. Every column is therefore
nonzero on all factors. If there is an odd factor it is unique and
the whole product has dimension 2r−1. The unit theorem supplies new
diagonals on all factors.
-/

namespace MultProduct

open Module Finset TraceSubrank

variable (K : Type) [Field K] {ι J : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [Fintype J] [DecidableEq J]
  [DecidableEq ι]

structure Block (φ : ∀ i, L i →ₗ[K] K) (A : Finset ι) (x y z : J → ∀ i, L i) : Prop where
  diagonal : MultProduct.Diagonal K L φ A x y z
  nonzero : ∀ i ∈ A, φ i ≠ 0
  maximum : Fintype.card J = capacity K L A
  nonempty : A.Nonempty
  no_split : ∀ S ⊂ A, S.Nonempty → ¬(Full K L φ S ∧ Full K L φ (A \ S))

namespace Block

variable {K L} [∀ i, FiniteDimensional K (L i)]
  {A S : Finset ι} {a : ι} {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}
  (h : Block K L φ A x y z)

include h

omit [∀ i, FiniteDimensional K (L i)] in
theorem swap12 : Block K L φ A y x z :=
  ⟨h.diagonal.swap12,h.nonzero,h.maximum,h.nonempty,h.no_split⟩

omit [∀ i, FiniteDimensional K (L i)] in
theorem swap23 : Block K L φ A x z y :=
  ⟨h.diagonal.swap23,h.nonzero,h.maximum,h.nonempty,h.no_split⟩

theorem strict_proper (hs : S ⊂ A) (hne : S.Nonempty) : capacity K L S < dim K y S := by
  apply lt_of_le_of_ne (h.diagonal.projection_lower h.nonzero h.maximum hs.1)
  intro he
  exact h.no_split _ hs hne (h.diagonal.swap23.split h.nonzero h.maximum hs.1 he.symm)

theorem units (j : J) (b : ι) (hb : b ∈ A) : x j b ≠ 0 := by
  classical
  intro hz
  let S := A.filter fun i => x j i ≠ 0
  have hs : S ⊂ A := ⟨filter_subset _ _, fun hin => (mem_filter.mp (hin hb)).2 hz⟩
  obtain ⟨i,hi,hx,_⟩ := h.diagonal.common j
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hx⟩⟩
  have hy := h.strict_proper hs hn
  have hw := h.swap23.strict_proper hs hn
  have hc : dim K y S + dim K z S ≤ finrank K (∀ i : S, L i) + 1 :=
    h.diagonal.cut_support h.nonzero j
  have hd := dimension_bound K L S
  omega

theorem odd_count :
    (A.filter fun i => Odd (finrank K (L i))).card ≤ 1 := by
  classical
  obtain ⟨j,_,_,_⟩ := dim_pos x A
    (h.diagonal.swap12.projection_lower h.nonzero h.maximum Subset.rfl) h.nonempty
  have hs : A.filter (fun i => x j i ≠ 0) = A := filter_true_of_mem (h.units j)
  have ht := h.diagonal.odd_support h.nonzero h.maximum j
  simpa only [hs] using ht

theorem odd_degree (ha : a ∈ A) (hd : Odd (finrank K (L a))) :
    (∑ i ∈ A, finrank K (L i)) + 1 = 2 * Fintype.card J := by
  have hp : 0 < (A.filter fun i => Odd (finrank K (L i))).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hd⟩⟩
  have ht := dimension_identity K L A
  have hc := h.odd_count
  rw [Module.finrank_pi_fintype,sum_coe_sort A (fun i => finrank K (L i)),← h.maximum] at ht
  omega

theorem factor {b : ι} {n : ℕ} (ha : a ∈ A) (hd : Odd (finrank K (L a)))
    (hb : b ∈ A) (hn : 2*n < finrank K (L b)) :
    OddMultiplication.Attains K (L b) n :=
  unit_factor h.diagonal hb (h.odd_degree ha hd) h.units h.swap12.units hn

#print axioms strict_proper
#print axioms units
#print axioms odd_count
#print axioms odd_degree
#print axioms factor

end Block

end MultProduct
