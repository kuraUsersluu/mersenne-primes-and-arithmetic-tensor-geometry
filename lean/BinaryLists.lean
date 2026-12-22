import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three normalized lists in a field

The distinguished input in each list is 1. The remaining columns
are indexed by J. Permuting the three lists leaves the hypotheses
unchanged. We write space K x for the span of the finite columns
and perp φ x for the annihilator of the list including 1.
-/

namespace BinarySubrank

open Module Finset Submodule

variable {K L J : Type} [Field K] [Field L] [Algebra K L]

def space (K : Type) [Field K] [Algebra K L] (x : J → L) : Submodule K L :=
  span K (Set.range x)

theorem in_space (K : Type) [Field K] [Algebra K L] (x : J → L) (i : J) :
    x i ∈ space K x := subset_span (Set.mem_range_self i)

def perp (φ : L →ₗ[K] K) (x : J → L) : Submodule K L where
  carrier := {v | φ v = 0 ∧ ∀ i, φ (v * x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [map_add,ha.1,hb.1,zero_add],fun i => by
      rw [add_mul,map_add,ha.2,hb.2,zero_add]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨by rw [map_smul,ha.1,smul_zero],fun i => by
      rw [smul_mul_assoc,map_smul,ha.2,smul_zero]⟩

theorem mem_perp {φ : L →ₗ[K] K} {x : J → L} {v : L} :
    v ∈ perp φ x ↔ φ v = 0 ∧ ∀ i, φ (v * x i) = 0 := Iff.rfl

theorem perp_zero {φ : L →ₗ[K] K} {x : J → L} {v u : L}
    (hv : v ∈ perp φ x) (hu : u ∈ space K x) : φ (v * u) = 0 := by
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    exact hv.2 j
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,map_add,ha,hb,zero_add]
  | smul c a _ ha => rw [mul_smul_comm,map_smul,ha,smul_zero]

variable [DecidableEq J]

structure Lists (φ : L →ₗ[K] K) (x y z : J → L) : Prop where
  one : φ 1 = 1
  x0 : ∀ i, φ (x i) = 0
  y0 : ∀ i, φ (y i) = 0
  z0 : ∀ i, φ (z i) = 0
  xy : ∀ i j, φ (x i * y j) = 0
  xz : ∀ i j, φ (x i * z j) = 0
  yz : ∀ i j, φ (y i * z j) = 0
  diag : ∀ i j k, φ (x i * y j * z k) = if i = j ∧ j = k then 1 else 0

namespace Lists

variable {φ : L →ₗ[K] K} {x y z : J → L} (h : Lists φ x y z)
include h

theorem swap12 : Lists φ y x z := by
  refine ⟨h.one,h.y0,h.x0,h.z0,fun i j => by rw [mul_comm,h.xy],h.yz,h.xz,?_⟩
  intro i j k
  rw [mul_comm (y i),h.diag]
  split <;> split <;> first | rfl | grind

theorem swap23 : Lists φ x z y := by
  refine ⟨h.one,h.x0,h.z0,h.y0,h.xz,h.xy,fun i j => by rw [mul_comm,h.yz],?_⟩
  intro i j k
  rw [mul_right_comm,h.diag]
  split <;> split <;> first | rfl | grind

theorem cycle : Lists φ y z x := h.swap12.swap23

theorem first (j : J) : x j ∈ perp φ y := ⟨h.x0 j,h.xy j⟩

theorem orthogonal : space K x ≤ perp φ y :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr h.first)

theorem entry {u : L} (hu : u ∈ space K x) {i j : J} (hne : i ≠ j) :
    φ (u * y i * z j) = 0 := by
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨k,rfl⟩ := ht
    rw [h.diag,if_neg (fun e => hne e.2)]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul,add_mul,map_add,ha,hb,zero_add]
  | smul c a _ ha => rw [smul_mul_assoc,smul_mul_assoc,map_smul,ha,smul_zero]

theorem shared {u v : L} (hu : u ∈ space K x) (hv : v ∈ space K y) (i : J) :
    φ (u * v * z i) = φ (u * y i * z i) * φ (x i * v * z i) := by
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    rw [h.diag]
    by_cases e : j = i
    · simp [e]
    rw [if_neg (fun he => e he.1), zero_mul,mul_comm (x j),h.swap12.entry hv e]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul,map_add,ha,hb]
  | smul c a _ ha =>
    rw [smul_mul_assoc,smul_mul_assoc,map_smul,ha,smul_mul_assoc,smul_mul_assoc,map_smul,
      smul_mul_assoc]

variable [Fintype J]

theorem expand {u : L} (hu : u ∈ space K x) : u = ∑ i, φ (u * y i * z i) • x i := by
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    rw [sum_eq_single j]
    · simp [h.diag]
    · intro k _ hk
      simp [h.diag,hk.symm]
    · simp
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [add_mul,map_add,add_smul,sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  | smul c a _ ha =>
    simp only [smul_mul_assoc,map_smul,smul_assoc,← smul_sum]
    exact congrArg (c • ·) ha

theorem independent : LinearIndependent K (fun i : Option J => i.elim (1 : L) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a he i
  rw [Fintype.sum_option] at he
  simp only [Option.elim] at he
  cases i with
  | none =>
    have hh := congrArg φ he
    simpa [map_sum,h.x0,h.one] using hh
  | some i =>
    have hh := congrArg (fun u => φ (u * y i * z i)) he
    simp only [add_mul,sum_mul,smul_mul_assoc,map_add,map_sum,map_smul,one_mul,h.yz,
      smul_zero,zero_add,zero_mul,map_zero] at hh
    rw [sum_eq_single i] at hh
    · simpa [h.diag] using hh
    · intro j _ hj
      simp [h.diag,hj]
    · simp

theorem independent_finite : LinearIndependent K x :=
  h.independent.comp (fun i : J => some i) (Option.some_injective J)

theorem dim : finrank K (space K x) = Fintype.card J :=
  finrank_span_eq_card h.independent_finite

end Lists

#print axioms perp_zero
#print axioms Lists.swap12
#print axioms Lists.swap23
#print axioms Lists.entry
#print axioms Lists.shared
#print axioms Lists.expand
#print axioms Lists.independent
#print axioms Lists.dim

end BinarySubrank
