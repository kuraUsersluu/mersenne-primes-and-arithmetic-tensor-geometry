import Mathlib.RingTheory.Trace.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A sum over an orbit as a field trace

Let a finite group H act on a set of columns X. Its action on scalars is
given by an identification with the Galois group of E over K. The field
at a column is the fixed field of its stabilizer. Its degree is the size
of the orbit. An equivariant row sums on that orbit to the trace of its
entry at the chosen column.
-/

namespace OrbitTrace

open MulAction Module IntermediateField

variable {H X : Type} [Group H] [MulAction H X]
  {K E : Type} [Field K] [Field E] [Algebra K E]

abbrev Component (σ : H ≃* (E ≃ₐ[K] E)) (a : X) : IntermediateField K E :=
  fixedField ((stabilizer H a).map σ.toMonoidHom)

def Equivariant (σ : H ≃* (E ≃ₐ[K] E)) (x : X → E) : Prop :=
  ∀ (g : H) (b : X), x (g • b) = σ g (x b)

variable (σ : H ≃* (E ≃ₐ[K] E))

theorem mem_component {a : X} {z : E} :
    z ∈ Component σ a ↔ ∀ g : H, g • a = a → σ g z = z := by
  rw [Component, mem_fixedField_iff]
  constructor
  · intro h g hg
    exact h (σ g) ⟨g,mem_stabilizer_iff.mpr hg,rfl⟩
  · rintro h _ ⟨g,hg,rfl⟩
    exact h g (mem_stabilizer_iff.mp hg)

def value {x : X → E} (h : Equivariant σ x) (a : X) : Component σ a :=
  ⟨x a, (mem_component σ).mpr fun g hg => (h g a).symm.trans (congrArg x hg)⟩

variable [FiniteDimensional K E] [IsGalois K E]

omit [IsGalois K E] in
theorem stabilizer_degree (a : X) :
    finrank (Component σ a) E = Nat.card (stabilizer H a) := by
  rw [Component, finrank_fixedField_eq_card]
  exact Nat.card_congr ((stabilizer H a).equivMapOfInjective σ.toMonoidHom σ.injective).symm.toEquiv

theorem degree (a : X) :
    finrank K (Component σ a) = Nat.card (orbit H a) := by
  letI : Finite H := Finite.of_injective σ σ.injective
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := stabilizer H a))
  calc
    _ = finrank K E := by rw [← stabilizer_degree σ a, finrank_mul_finrank]
    _ = Nat.card H := (IsGalois.card_aut_eq_finrank K E).symm.trans (Nat.card_congr σ.symm.toEquiv)
    _ = _ := (Nat.card_congr (orbitProdStabilizerEquivGroup H a).symm).trans (Nat.card_prod _ _)

private theorem sum_group [Fintype H] (a : X) [Fintype (orbit H a)]
    (x : X → E) :
    (∑ g : H, x (g • a)) = Nat.card (stabilizer H a) • ∑ b : orbit H a, x b := by
  classical
  letI := Fintype.ofFinite (stabilizer H a)
  let e := (orbitProdStabilizerEquivGroup H a).symm
  have he (g : H) : ((e g).1 : X) = g • a := rfl
  calc
    _ = ∑ z : orbit H a × stabilizer H a, x z.1 :=
      Fintype.sum_equiv e _ _ fun g => congrArg x (he g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.smul_sum, Nat.card_eq_fintype_card]
      simp

variable [CharZero K]

theorem orbit_sum (a : X) [Fintype (orbit H a)]
    {x : X → E} (h : Equivariant σ x) :
    algebraMap K E (Algebra.trace K (Component σ a) (value σ h a)) =
      ∑ b : orbit H a, x b := by
  classical
  letI : Finite H := Finite.of_injective σ σ.injective
  letI := Fintype.ofFinite H
  letI : CharZero E := Algebra.charZero_of_charZero K E
  let y := value σ h a
  have hc : (Nat.card (stabilizer H a) : E) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := stabilizer H a)).ne'
  apply mul_left_cancel₀ hc
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_group a x]
  have htrace := trace_eq_sum_automorphisms (K := K) (algebraMap (Component σ a) E y)
  rw [← Algebra.trace_trace (S := Component σ a), Algebra.trace_algebraMap,
    stabilizer_degree σ a, map_nsmul, map_nsmul] at htrace
  refine htrace.trans ?_
  exact Fintype.sum_equiv σ.symm.toEquiv _ _ fun g =>
    (congrArg (fun f : E ≃ₐ[K] E => f (x a)) (σ.apply_symm_apply g).symm).trans (h _ a).symm

#print axioms mem_component
#print axioms degree
#print axioms orbit_sum

end OrbitTrace
