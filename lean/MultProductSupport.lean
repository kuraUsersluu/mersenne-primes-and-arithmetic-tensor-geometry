import MultProductUpper

/-!
# Odd degrees in the support of a column

The upper bound is strict if a column in any of the three lists is
nonzero on two odd-degree components. More generally each missing
diagonal entry allows at most two additional odd-degree components.
-/

namespace MultProduct.Diagonal

open Finset Module Submodule TraceSubrank

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
  {φ : ∀ i, L i →ₗ[K] K} {J : Type} [Fintype J] [DecidableEq J]
  {A S : Finset ι} {x y z : J → ∀ i, L i}

/-- On any collection of components the projected span has dimension
at least its share of the bound when the diagonal has maximum size. -/
theorem projection_lower (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A) (hS : S ⊆ A) :
    capacity K L S ≤ finrank K (span K (Set.range (project K L S ∘ y))) := by
  classical
  have hb := h.projection_bound hφ hS
  have hs : capacity K L (A \ S) + capacity K L S = capacity K L A := sum_sdiff hS
  omega

omit [∀ i, FiniteDimensional K (L i)] in
/-- At equality the columns indexed by the complement of a basis give
a maximum diagonal on the complementary factors. -/
theorem complement_of_maximum [DecidableEq ι] (h : MultProduct.Diagonal K L φ A x y z)
    (ht : Fintype.card J = capacity K L A) (hS : S ⊆ A)
    (he : finrank K (span K (Set.range (project K L S ∘ y))) = capacity K L S) :
    ∃ (s : Finset J) (w : s → ∀ i, L i),
      s.card = capacity K L (A \ S) ∧ (∀ j, project K L S (w j) = 0) ∧
      MultProduct.Diagonal K L φ (A \ S) (fun i : s => x i) w (fun k => z k) := by
  have hs : capacity K L (A \ S) + capacity K L S = capacity K L A := sum_sdiff hS
  exact h.complement hS (by omega)

variable [∀ i, DecidableEq (L i)]

theorem support_bound (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (a : J) :
    let S := A.filter fun i => x a i ≠ 0
    2 * Fintype.card J + (S.filter fun i => Odd (finrank K (L i))).card ≤
      2 * capacity K L A + 1 := by
  classical
  intro S
  have hs : S ⊆ A := filter_subset _ _
  have hy := h.projection_bound hφ hs
  have hz := h.swap23.projection_bound hφ hs
  have he : finrank K (span K (Set.range (project K L S ∘ y))) +
      finrank K (span K (Set.range (project K L S ∘ z))) ≤ finrank K (∀ i : S, L i) + 1 :=
    h.cut_support hφ a
  have hsum : capacity K L (A \ S) + capacity K L S = capacity K L A := sum_sdiff hs
  have hdim := dimension_identity K L S
  omega

theorem odd_support (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A) (a : J) :
    let S := A.filter fun i => x a i ≠ 0
    (S.filter fun i => Odd (finrank K (L i))).card ≤ 1 := by
  intro S
  have he : 2 * Fintype.card J + (S.filter fun i => Odd (finrank K (L i))).card ≤
      2 * capacity K L A + 1 := h.support_bound hφ a
  omega

theorem three_supports (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A) (a : J) :
    ((A.filter fun i => x a i ≠ 0).filter fun i => Odd (finrank K (L i))).card ≤ 1 ∧
    ((A.filter fun i => y a i ≠ 0).filter fun i => Odd (finrank K (L i))).card ≤ 1 ∧
    ((A.filter fun i => z a i ≠ 0).filter fun i => Odd (finrank K (L i))).card ≤ 1 :=
  ⟨h.odd_support hφ ht a, h.swap12.odd_support hφ ht a, h.swap23.swap12.odd_support hφ ht a⟩

/-- On the support of a column meeting an odd-degree component both
other projections have dimension exactly the sum of the half-degrees
rounded up separately. -/
theorem projection_eq (h : MultProduct.Diagonal K L φ A x y z)
    (hφ : ∀ i ∈ A, φ i ≠ 0) (ht : Fintype.card J = capacity K L A) (a : J)
    (ho : ∃ i ∈ A, x a i ≠ 0 ∧ Odd (finrank K (L i))) :
    let S := A.filter fun i => x a i ≠ 0
    finrank K (span K (Set.range (project K L S ∘ y))) = capacity K L S ∧
    finrank K (span K (Set.range (project K L S ∘ z))) = capacity K L S := by
  intro S
  have hs : S ⊆ A := filter_subset _ _
  have hy := h.projection_lower hφ ht hs
  have hz := h.swap23.projection_lower hφ ht hs
  have he : finrank K (span K (Set.range (project K L S ∘ y))) +
      finrank K (span K (Set.range (project K L S ∘ z))) ≤ finrank K (∀ i : S, L i) + 1 :=
    h.cut_support hφ a
  obtain ⟨i,hi,hx,hd⟩ := ho
  have hpos : 0 < (S.filter fun i => Odd (finrank K (L i))).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hx⟩,hd⟩⟩
  have hdim := dimension_identity K L S
  omega

#print axioms projection_lower
#print axioms complement_of_maximum
#print axioms support_bound
#print axioms odd_support
#print axioms three_supports
#print axioms projection_eq

end MultProduct.Diagonal
