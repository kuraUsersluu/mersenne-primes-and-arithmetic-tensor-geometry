import ProductDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Dimensions of spaces preserved by multiplication

A space preserved by multiplication by t is a vector space over K(t).
When [L : K] = 2n + 1 and the degree of t is at least four, such a
space cannot have dimension n - 1, n or n + 1 over K.
-/

namespace BinaryAnchor

open Module Submodule ProductSpaces

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] {n : ℕ} {t u : L}

private theorem preserved_by_adjoin (V : Submodule K L)
    (h : V.map (LinearMap.mulLeft K t) ≤ V)
    {x : L} (hx : x ∈ IntermediateField.adjoin K ({t} : Set L)) :
    ∀ w ∈ V, x * w ∈ V := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = t := hx
    exact fun w hw => h ⟨w, hw, rfl⟩
  | algebraMap x =>
    intro w hw
    rw [← Algebra.smul_def]
    exact V.smul_mem x hw
  | add x y _ _ ihx ihy =>
    intro w hw
    rw [add_mul]
    exact V.add_mem (ihx w hw) (ihy w hw)
  | inv x _ ih =>
    intro w hw
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, zero_mul]
      exact V.zero_mem
    have hle : V.map (LinearMap.mulLeft K x) ≤ V := by
      rintro _ ⟨y, hy, rfl⟩
      exact ih y hy
    have he := Submodule.eq_of_le_of_finrank_eq hle (translate_dim V hx0)
    obtain ⟨a, ha, rfl⟩ := show w ∈ V.map (LinearMap.mulLeft K x) by rwa [he]
    change x⁻¹ * (x * a) ∈ V
    rwa [inv_mul_cancel_left₀ hx0]
  | mul x y _ _ ihx ihy =>
    intro w hw
    rw [mul_assoc]
    exact ihx _ (ihy w hw)

private theorem preserved_rank_dvd (V : Submodule K L)
    (h : V.map (LinearMap.mulLeft K t) ≤ V) :
    finrank K (IntermediateField.adjoin K ({t} : Set L)) ∣ finrank K V := by
  let F := IntermediateField.adjoin K ({t} : Set L)
  let W : Submodule F L :=
    { carrier := V
      zero_mem' := V.zero_mem
      add_mem' := fun hx hy => V.add_mem hx hy
      smul_mem' := fun a x hx => preserved_by_adjoin V h a.property x hx }
  exact ⟨finrank F W, (Module.finrank_mul_finrank K F W).symm⟩

theorem degree_of_anchor_span (A : Submodule K L)
    (hu : u ≠ 0) (ha : A = span K {u, t * u, t * (t * u)})
    (ha4 : 4 ≤ finrank K ↥(A ⊔ A.map (LinearMap.mulLeft K t))) :
    4 ≤ finrank K (IntermediateField.adjoin K ({t} : Set L)) := by
  let F := IntermediateField.adjoin K ({t} : Set L)
  let P := F.toSubalgebra.toSubmodule
  let Q := P.map (LinearMap.mulLeft K u)
  have ht : t ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hmul (w : L) (hw : w ∈ Q) : t * w ∈ Q := by
    obtain ⟨x, hx, rfl⟩ := hw
    refine ⟨t * x, F.mul_mem ht hx, ?_⟩
    change u * (t * x) = t * (u * x)
    rw [mul_left_comm]
  have hmem : u ∈ Q := ⟨1, F.one_mem, mul_one u⟩
  have hle : A ≤ Q := by
    rw [ha]
    apply span_le.mpr
    rintro _ (rfl | rfl | rfl)
    · exact hmem
    · exact hmul _ hmem
    · exact hmul _ (hmul _ hmem)
  have hle' : A ⊔ A.map (LinearMap.mulLeft K t) ≤ Q := by
    refine sup_le hle ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmul x (hle hx)
  have he := ha4.trans (finrank_mono hle')
  change 4 ≤ finrank K (P.map (LinearMap.mulLeft K u)) at he
  rw [translate_dim _ hu] at he
  exact he

theorem anchor_strict_growth (V : Submodule K L)
    (hd : finrank K L = 2 * n + 1)
    (ht4 : 4 ≤ finrank K (IntermediateField.adjoin K ({t} : Set L)))
    (hlo : n - 1 ≤ finrank K V) (hhi : finrank K V ≤ n + 1) :
    finrank K V < finrank K ↥(V ⊔ V.map (LinearMap.mulLeft K t)) := by
  apply finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge le_sup_left
  intro h
  let F := IntermediateField.adjoin K ({t} : Set L)
  have hv : finrank K F ∣ finrank K V :=
    preserved_rank_dvd V (t := t) (le_sup_right.trans h)
  have hl : finrank K F ∣ 2 * n + 1 :=
    ⟨finrank F L, ((Module.finrank_mul_finrank K F L).trans hd).symm⟩
  have hv2 : finrank K F ∣ 2 * finrank K V := dvd_mul_of_dvd_right hv _
  change 4 ≤ finrank K F at ht4
  by_cases he : finrank K V ≤ n
  · have hlt := Nat.le_of_dvd (by omega : 0 < 2 * n + 1 - 2 * finrank K V)
      (Nat.dvd_sub hl hv2)
    omega
  · have hlt := Nat.le_of_dvd (by omega : 0 < 2 * finrank K V - (2 * n + 1))
      (Nat.dvd_sub hv2 hl)
    omega

#print axioms degree_of_anchor_span
#print axioms anchor_strict_growth

end BinaryAnchor
