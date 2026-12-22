import HullCubicForms
import HullCubicRank
import HullStar

/-!
# The graph attached to a functional on cubic products

The forms u ↦ f(xᵣ u) descend to the binary plane of projected products.
The common-kernel lemma forces their nonzero restrictions to coincide.
On the mixed products this one nonzero restriction is either a star
or a complete graph after the distinguished column is removed.
-/

namespace BinaryHull

open Module Submodule Plane
local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

def onRow (f : L →ₗ[K] K) (r : Fin n) : L →ₗ[K] K :=
  f.comp (LinearMap.mulLeft K (column X r))

noncomputable def projectedForm (i : Fin n) (f : L →ₗ[K] K) (r : Fin n) :
    productPlane X D i →ₗ[K] K :=
  (onRow X f r).domRestrict (productPlane X D i)

include h

theorem form_entry {i : Fin n} {f : L →ₗ[K] K} (hf : Vanishes X D i f)
    (r : Fin n) {s t : Fin n} (hst : s ≠ t) :
    projectedForm X D i f r (productEntry X D h i s t) =
      f (column X r * (column X s * column X t)) := by
  change f (column X r * (productEntry X D h i s t).val) = _
  rw [product_entry_val X D h i hst,cut_evaluation X D h hf]

omit h in
theorem row_killed {i : Fin n} {f : L →ₗ[K] K} (hf : Vanishes X D i f)
    (u : L) (hu : u ∈ productKernel X D) : f (column X i * u) = 0 :=
  hf u hu.2 (congrFun (show D u = 0 from hu.1) i)

variable [FiniteDimensional K L] (hn : 7 ≤ n)
  (hd : finrank K (LinearMap.range X * LinearMap.range X) = 2*n+1)
include hn hd

theorem onRow_dichotomy {i : Fin n} {f : L →ₗ[K] K} (hf : Vanishes X D i f)
    {l : Fin n} (hli : l ≠ i) {u : L} (hu : u ∈ productKernel X D)
    (hne : f (column X l * u) ≠ 0) (r : Fin n) :
    (∀ a ∈ productKernel X D, f (column X r * a) = 0) ∨
    (∀ a ∈ productKernel X D, f (column X r * a) = onRow X f l a) := by
  by_cases hri : r = i
  · subst r
    exact Or.inl (row_killed X D hf)
  let I := {j : Fin n // j ≠ i}
  let p : I → I → productPlane X D i := fun a b => productEntry X D h i a b
  let q : I → productPlane X D i →ₗ[K] K := fun a => projectedForm X D i f a
  have hc : 4 ≤ Fintype.card I := by
    change 4 ≤ Fintype.card {j : Fin n // ¬j = i}
    rw [Fintype.card_subtype_compl (fun j : Fin n => j = i), Fintype.card_subtype_eq,
      Fintype.card_fin]
    omega
  have he (a : I) (v : L) (hv : v ∈ productKernel X D) :
      q a ⟨cut (rowSpace X D i) v, ⟨v,hv,rfl⟩⟩ = f (column X a * v) :=
    cut_evaluation X D h hf a v
  have hl : q ⟨l,hli⟩ ≠ 0 := by
    intro hz
    apply hne
    have he' := he ⟨l,hli⟩ u hu
    rw [hz] at he'
    exact he'.symm
  have ht : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c → q a (p b c) = q b (p a c) := by
    intro a b c _ hac hbc
    unfold q p
    rw [form_entry X D h hf _ (fun he => hbc (Subtype.ext he)),
      form_entry X D h hf _ (fun he => hac (Subtype.ext he)),mul_left_comm]
  have H := row_forms p q hc (product_plane_rank X D h hd i)
    (fun a b => product_entry_symmetric X D h i a b) (product_span X D h hn hd i)
    (product_difference X D h hn i) ht ⟨l,hli⟩ hl ⟨r,hri⟩
  rcases H with hh|hh
  · left
    intro v hv
    have he' := he ⟨r,hri⟩ v hv
    rw [hh] at he'
    exact he'.symm
  right
  intro v hv
  have he' := he ⟨r,hri⟩ v hv
  rw [hh, he ⟨l,hli⟩ v hv] at he'
  exact he'.symm

theorem graph_exists
    (hb : 2*n < finrank K (LinearMap.range X * productKernel X D)) (i : Fin n) :
    ∃ (β : L →ₗ[K] K) (c : Fin n), ∀ r s, r ≠ s → β (column X r * column X s) =
        if i = r ∨ i = s then 0 else if c = i ∨ c = r ∨ c = s then 1 else 0 := by
  obtain ⟨f,hf,l,hli,u,hu,hne⟩ := choose_cubic_form X D h hd hb i
  let β := onRow X f l
  have hz (r : Fin n) (hri : r ≠ i) : β (column X i * column X r) = 0 := by
    have he := Vanishes.row X D i f hf l (column X i * column X r) (row_mem X D h i
      (show (Pi.single r 1 : Fin n → K) i = 0 from Pi.single_eq_of_ne hri.symm _)) h
    exact he
  have hr (r : Fin n) (hri : r ≠ i) : ∃ s, s ≠ r ∧ β (column X r * column X s) ≠ 0 := by
    by_contra! he
    exact hne (two_rows X D h hn hd r i hri β he hz u hu)
  exact ⟨β, star_or_clique X (productKernel X D) i f β
    (fun _ _ => mixed_product_mem X D h) hz hr ⟨l,hli,fun _ _ => rfl⟩
    (onRow_dichotomy X D h hn hd hf hli hu hne)⟩

#print axioms form_entry
#print axioms row_killed
#print axioms onRow_dichotomy
#print axioms graph_exists

end BinaryHull
