import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Two

/-!
# Power bases for two binary diagonals

An element of order p generates the extension of degree d when p divides
2^d - 1 and none of the smaller positive exponents work. This gives actual
linear functionals on the field with prescribed values on the first d powers.
-/

namespace BinarySubrank

open Module

variable {L : Type} [Field L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]

theorem prescribe_powers {d p r : ℕ} [NeZero d] {a : L}
    (hd : finrank (ZMod 2) L = d) (ho : orderOf a = p) (hp : p ≠ 0)
    (hmin : ∀ i : Fin d, 0 < i.val → ¬ p ∣ 2 ^ i.val - 1)
    (w : Fin r → ℕ → ZMod 2) :
    ∃ D : Fin r → L →ₗ[ZMod 2] ZMod 2, ∀ k i, i < d → D k (a ^ i) = w k i := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at ho
    exact hp ho.symm
  let E := IntermediateField.adjoin (ZMod 2) ({a} : Set L)
  let b : E := ⟨a, IntermediateField.mem_adjoin_simple_self (ZMod 2) a⟩
  have hb : b ≠ 0 := fun h => ha (congrArg (fun z : E => (z : L)) h)
  have hi := IsIntegral.of_finite (ZMod 2) a
  have hdeg : (minpoly (ZMod 2) a).natDegree = d := by
    refine le_antisymm ((minpoly.natDegree_le a).trans_eq hd) ?_
    by_contra! hlt
    letI : Finite E := Module.finite_of_finite (ZMod 2)
    letI : Fintype E := Fintype.ofFinite E
    have he : finrank (ZMod 2) E = (minpoly (ZMod 2) a).natDegree :=
      IntermediateField.adjoin.finrank hi
    have hz := FiniteField.pow_card_sub_one_eq_one b hb
    rw [← FiniteField.pow_finrank_eq_card 2 E, he] at hz
    have hz' := congrArg (fun z : E => (z : L)) hz
    change (↑(b ^ _ : E) : L) = 1 at hz'
    rw [IntermediateField.coe_pow] at hz'
    apply hmin ⟨_, hlt⟩ (minpoly.natDegree_pos hi)
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one hz'
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => a ^ i.val) := by
    rw [← hdeg]
    exact linearIndependent_pow a
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    (show Fintype.card (Fin d) = finrank (ZMod 2) L from (Fintype.card_fin _).trans hd.symm)
  refine ⟨fun k => B.constr (ZMod 2) (fun i => w k i.val), ?_⟩
  intro k i hi'
  have hB : B ⟨i, hi'⟩ = a ^ i := by
    unfold B
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [← hB, Basis.constr_basis]

#print axioms prescribe_powers

end BinarySubrank
