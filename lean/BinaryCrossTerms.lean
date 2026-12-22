import BinaryDimensions

/-!
# Cross products with one coefficient fixed

For fixed j all products xᵢ yⱼ with i ≠ j have the same coefficient
modulo the span V of y, when measured along xᵢ. After subtracting
that multiple of xᵢ the remaining element of V has no coordinates
outside i and j.
-/

namespace BinarySubrank.Lists

open Finset Module

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L] {x y z : J → L} {φ : L →ₗ[ZMod 2] ZMod 2}
  (h : Lists φ x y z) (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
  (hxx : ∀ i j, φ (x i * x j) = 1)

include h hd hxx

private theorem cross_pair {i j : J} (hij : i ≠ j) :
    ∃ a : ZMod 2, x i * y j - a • x i ∈ space (ZMod 2) y ∧
      ∀ k, φ (x i * y j * x k) = a := by
  have hp : x i * y j ∈ perp φ z :=
    ⟨h.xy i j,fun k => by rw [h.diag,if_neg (fun he => hij he.1)]⟩
  have hx : x i ∉ space (ZMod 2) y := by
    intro hm
    exact one_ne_zero ((hxx i i).symm.trans (perp_zero (h.first i) hm))
  have ha : ∃ a : ZMod 2, x i * y j - a • x i ∈ space (ZMod 2) y := by
    rcases codim_one h.cycle.orthogonal (by rw [h.swap23.swap12.perp_dim hd,h.cycle.dim])
        (h.swap23.first i) hx hp with h₀ | h₁
    · exact ⟨0,by rwa [zero_smul,sub_zero]⟩
    · exact ⟨1,by rwa [one_smul]⟩
  obtain ⟨a,ha⟩ := ha
  refine ⟨a,ha,fun k => ?_⟩
  have he := (h.swap12.orthogonal ha).2 k
  rwa [sub_mul,map_sub,smul_mul_assoc,map_smul,hxx,smul_eq_mul,mul_one,sub_eq_zero] at he

/-- The coefficient in the one-dimensional quotient depends only on j. -/
theorem cross_quotient (j : J) :
    ∃ A : ZMod 2, ∀ i, i ≠ j → x i * y j - A • x i ∈ space (ZMod 2) y := by
  by_cases hp : ∃ k : J, k ≠ j
  · obtain ⟨k,hkj⟩ := hp
    obtain ⟨A,_,hA⟩ := h.cross_pair hd hxx hkj
    refine ⟨A,fun i hij => ?_⟩
    obtain ⟨a,ha,he⟩ := h.cross_pair hd hxx hij
    have haA : a = A := by
      rw [← he k,← hA i]
      exact congrArg φ (by ac_rfl)
    rwa [← haA]
  · exact ⟨0,fun i hij => (hp ⟨i,hij⟩).elim⟩

/-- Moving the subtracted multiple from row i to row k gives
φ((xᵢ yⱼ − A xᵢ)xₖ zₖ) = φ((xₖ yⱼ − A xₖ)xᵢ zₖ) = 0.
This avoids choosing a second quotient coefficient for the z-list. -/
theorem cross_form (j : J) :
    ∃ A : ZMod 2, ∀ i, i ≠ j → ∃ B D : ZMod 2,
      x i * y j = A • x i + B • y i + D • y j := by
  obtain ⟨A,hA⟩ := h.cross_quotient hd hxx j
  refine ⟨A,fun i hij => ?_⟩
  let c (k : J) := φ ((x i * y j - A • x i) * x k * z k)
  have hc (k : J) (hki : k ≠ i) (hkj : k ≠ j) : c k = 0 := by
    have he : (x i * y j - A • x i) * x k = (x k * y j - A • x k) * x i := by
      rw [sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,mul_comm (x k) (x i)]
      exact congrArg (· - A • (x i * x k)) (by ac_rfl)
    unfold c
    rw [he]
    exact h.swap12.entry (hA k hkj) hki.symm
  have hp : x i * y j - A • x i = c i • y i + c j • y j := by
    calc
      _ = ∑ k, c k • y k := h.swap12.expand (hA i hij)
      _ = ∑ k ∈ ({i,j} : Finset J), c k • y k := by
        symm
        refine sum_subset (subset_univ _) ?_
        intro k _ hk
        simp only [mem_insert,mem_singleton,not_or] at hk
        rw [hc k hk.1 hk.2,zero_smul]
      _ = _ := by rw [sum_insert (by simpa using hij),sum_singleton]
  exact ⟨c i,c j,by rw [sub_eq_iff_eq_add.mp hp,add_comm _ (A • x i),add_assoc]⟩

#print axioms cross_quotient
#print axioms cross_form

end BinarySubrank.Lists
