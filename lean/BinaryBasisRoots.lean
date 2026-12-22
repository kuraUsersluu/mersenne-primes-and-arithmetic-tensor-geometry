import BinaryWitnessBasis

/-!
# Selecting a root and prescribing values on its powers

Every root fixed by the d-th iterate of Frobenius lies in the field of
cardinality 2^d. When each proper divisor of d divides m, excluding the
fixed points of the m-th iterate ensures that a root generates the field.
-/

namespace BinarySubrank

open Module Polynomial

variable {L : Type} [Field L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]

theorem exists_frobenius_root [CharP L 2] {d : ℕ} (hd : finrank (ZMod 2) L = d)
    (f : L[X]) (hf : f.degree ≠ 0)
    (hr : ∀ (E : Type) [Field E] [Algebra L E] [CharP E 2] (a : E),
      aeval a f = 0 → a ^ (2^d) = a) :
    ∃ a : L, f.eval a = 0 := by
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  obtain ⟨b, hb⟩ := (SplittingField.splits f).exists_eval_eq_zero (by rw [degree_map]; exact hf)
  have hb' : aeval b f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hb
  have he := hr f.SplittingField b hb'
  rw [← hd, FiniteField.pow_finrank_eq_natCard 2 L] at he
  have hs : Splits (X ^ Nat.card L - X : L[X]) := Polynomial.splits_X_pow_nat_card_sub_X
  have hx : ((X ^ Nat.card L - X : L[X]).map (algebraMap L f.SplittingField)).IsRoot b := by
    simp only [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X,
      eval_sub, eval_pow, eval_X, he, sub_self]
  obtain ⟨a, rfl⟩ := hs.mem_range_of_isRoot
    (FiniteField.X_pow_card_sub_X_ne_zero L Finite.one_lt_card) hx
  refine ⟨a, (algebraMap L f.SplittingField).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, hb']

theorem prescribe_frobenius {d m r : ℕ} {a : L}
    (hd : finrank (ZMod 2) L = d)
    (hn : a ^ (2^m) ≠ a)
    (hdiv : ∀ i : Fin d, i.val ∣ d → i.val ∣ m)
    (w : Fin r → ℕ → ZMod 2) :
    ∃ D : Fin r → L →ₗ[ZMod 2] ZMod 2, ∀ k i, i < d → D k (a ^ i) = w k i := by
  let E := IntermediateField.adjoin (ZMod 2) ({a} : Set L)
  let b : E := ⟨a, IntermediateField.mem_adjoin_simple_self (ZMod 2) a⟩
  have hi := IsIntegral.of_finite (ZMod 2) a
  have hdeg : (minpoly (ZMod 2) a).natDegree = d := by
    refine le_antisymm ((minpoly.natDegree_le a).trans_eq hd) ?_
    by_contra! hlt
    letI : Finite E := Module.finite_of_finite (ZMod 2)
    letI : Fintype E := Fintype.ofFinite E
    have he : finrank (ZMod 2) E = (minpoly (ZMod 2) a).natDegree :=
      IntermediateField.adjoin.finrank hi
    have hdvd : finrank (ZMod 2) E ∣ d :=
      ⟨finrank E L, (Module.finrank_mul_finrank (ZMod 2) E L |>.trans hd).symm⟩
    obtain ⟨n, hn'⟩ := hdiv ⟨_, he.trans_lt hlt⟩ hdvd
    have hb : b ^ (2 ^ m) = b := by
      change m = finrank (ZMod 2) E * n at hn'
      rw [hn', pow_mul, FiniteField.pow_finrank_eq_card 2 E]
      exact FiniteField.pow_card_pow n b
    have hb' := congrArg (fun z : E => (z : L)) hb
    change (↑(b ^ _ : E) : L) = a at hb'
    rw [IntermediateField.coe_pow] at hb'
    exact hn hb'
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => a ^ i.val) := by
    rw [← hdeg]
    exact linearIndependent_pow a
  letI : NeZero d := ⟨by rw [← hd]; exact Module.finrank_pos.ne'⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    (show Fintype.card (Fin d) = finrank (ZMod 2) L from (Fintype.card_fin _).trans hd.symm)
  refine ⟨fun k => B.constr (ZMod 2) (fun i => w k i.val), ?_⟩
  intro k i hi'
  have hB : B ⟨i, hi'⟩ = a ^ i := by
    unfold B
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [← hB, Basis.constr_basis]

#print axioms exists_frobenius_root
#print axioms prescribe_frobenius

end BinarySubrank
