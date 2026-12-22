import CubicLinear
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Scalar common remainders

For a fixed row i, the scalar Aⱼᵢ determines j among all the other indices.
A nonzero remainder forces constant symmetric sums. A zero remainder
would make columns with the same coefficient proportional.
-/

namespace ProjectedCubic

open IntermediateField

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  {u : I → L} {A : I → I → K} {c : K}

private theorem scalar_column
    (hi : LinearIndependent K (fun p : Option I => p.elim (1 : L) u))
    (hp : Products (algebraMap K L c) u A) (i j : I) (hij : i ≠ j) :
    u j = (algebraMap K L (A i j) * u i + algebraMap K L c) /
      (u i - algebraMap K L (A j i)) := by
  have hn : u i - algebraMap K L (A j i) ≠ 0 := by
    obtain ⟨d,hd,he⟩ := coordinate hi (some i)
    have hd' : d (u i) = 1 := hd
    have h1 : d 1 = 0 := he none (by simp)
    intro h
    have ht := congrArg d (sub_eq_zero.mp h)
    rw [hd', Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero] at ht
    exact one_ne_zero ht
  apply (eq_div_iff hn).mpr
  have h := hp i j hij
  simp only [Algebra.smul_def] at h
  linear_combination h

theorem scalar_generation
    (hi : LinearIndependent K (fun p : Option I => p.elim (1 : L) u))
    (hp : Products (algebraMap K L c) u A) (i : I) :
    adjoin K (Set.range u) = adjoin K ({u i} : Set L) := by
  let E := adjoin K ({u i} : Set L)
  have hu : u i ∈ E := mem_adjoin_simple_self K (u i)
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    by_cases h : i = j
    · subst j
      exact hu
    rw [scalar_column hi hp i j h]
    exact E.div_mem (E.add_mem (E.mul_mem (E.algebraMap_mem _) hu) (E.algebraMap_mem _))
      (E.sub_mem hu (E.algebraMap_mem _))
  exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin K _ ⟨i, rfl⟩))

variable [Fintype I]

theorem constant_pair_sum (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (fun p : Option I => p.elim (1 : L) u))
    (hp : Products (algebraMap K L c) u A) (hc : c ≠ 0) :
    ∃ b : K, ∀ i j, i ≠ j → A i j + A j i = b := by
  obtain ⟨d, hd, he⟩ := coordinate hi none
  have h1 : d 1 = 1 := hd
  have hu (i : I) : d (u i) = 0 := he (some i) (by simp)
  apply edge_constant hn (fun i j => A i j + A j i) (fun i j => add_comm _ _)
  intro i j k hij hjk hik
  have h := associativity hp i j k hij hjk hik
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul] at h
  have hv := congrArg d h
  simp only [map_sub, map_add, map_smul, hu, h1, smul_eq_mul, mul_one, mul_zero,
    sub_zero, add_zero, zero_add] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_right hc
  linear_combination -hz

theorem scalar_row_injective (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (fun p : Option I => p.elim (1 : L) u))
    (hp : Products (algebraMap K L c) u A) (i : I) :
    Function.Injective (fun j : {j : I // i ≠ j} => A j.val i) := by
  rintro ⟨j,hij⟩ ⟨k,hik⟩ h
  change A j i = A k i at h
  apply Subtype.ext
  change j = k
  by_cases hc : c = 0
  · by_contra hjk
    have hj := scalar_column hi hp i j hij
    have hk := scalar_column hi hp i k hik
    rw [hc, map_zero, add_zero, h] at hj
    rw [hc, map_zero, add_zero] at hk
    have he : A i k • u j = A i j • u k := by
      rw [hj, hk, Algebra.smul_def, Algebra.smul_def, div_eq_mul_inv]
      ring
    obtain ⟨d, hd, hd'⟩ := coordinate hi (some j)
    have hdj : d (u j) = 1 := hd
    have hdk : d (u k) = 0 := hd' (some k) (by simp [hjk])
    have hz : A i k = 0 := by simpa [hdj, hdk] using congrArg d he
    rw [hz, map_zero, zero_mul, zero_div] at hk
    exact hi.ne_zero (some k) hk
  obtain ⟨b,hb⟩ := constant_pair_sum hn hi hp hc
  have he : A i j = A i k := by
    have hv := (hb i j hij).trans (hb i k hik).symm
    rw [h] at hv
    exact add_right_cancel hv
  have hu : u j = u k := by rw [scalar_column hi hp i j hij, scalar_column hi hp i k hik, he, h]
  exact Option.some.inj (show some j = some k from hi.injective hu)

theorem scalar_bound [Fintype K] (hn : 3 ≤ Fintype.card I)
    (hi : LinearIndependent K (fun p : Option I => p.elim (1 : L) u))
    (hp : Products (algebraMap K L c) u A) :
    Fintype.card I + 1 ≤ Fintype.card K + 2 := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let f (j : I) : Option K := if i = j then none else some (A j i)
  have hf : Function.Injective f := by
    intro j k h
    by_cases hij : i = j
    · subst j
      simpa [f] using h
    by_cases hik : i = k
    · simp [f, hik] at h
      exact h.symm
    have he : A j i = A k i := by simpa [f, hij, hik] using h
    have hs : (⟨j, hij⟩ : {j : I // i ≠ j}) = ⟨k, hik⟩ := scalar_row_injective hn hi hp i he
    exact congrArg Subtype.val hs
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_option] at h
  omega

#print axioms scalar_generation
#print axioms constant_pair_sum
#print axioms scalar_row_injective
#print axioms scalar_bound

end ProjectedCubic
