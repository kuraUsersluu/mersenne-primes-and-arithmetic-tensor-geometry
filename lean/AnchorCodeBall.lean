import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Powerset

/-!
# A packing bound for binary linear codes

Allow arbitrary values on k coordinates and prescribe weight r on
the complement. If there are more choices than cosets, a difference
of two words gives a nonzero codeword of weight at most k + 2r.
-/

namespace BinaryAnchor

open Module Finset
local notation "K" => ZMod 2

variable {m c : ℕ}

theorem light_word_ball (V : Submodule K (Fin m → K)) (k r : ℕ)
    (hk : k ≤ m) (hb : 2^c < 2^k * Nat.choose (m-k) r)
    (hd : m ≤ finrank K V + c) :
    ∃ v ∈ V, v ≠ 0 ∧ (univ.filter fun i => v i ≠ 0).card ≤ k + 2*r := by
  classical
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin m)).card by simpa using hk)
  let R := (univ : Finset (Fin m)) \ T
  have hR : R.card = m - k := by
    rw [show R = univ \ T from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, hT]
  let P := T.powerset ×ˢ R.powersetCard r
  have hP : Fintype.card ↥P = 2^k * Nat.choose (m-k) r := by
    unfold P
    rw [Fintype.card_coe, card_product, card_powerset,
      card_powersetCard, hR, hT]
  let w : ↥P → Fin m → K := fun p i =>
    if i ∈ T then (if i ∈ p.val.1 then 1 else 0) else (if i ∈ p.val.2 then 1 else 0)
  have first (p : ↥P) : p.val.1 ⊆ T := mem_powerset.mp (mem_product.mp p.property).1
  have second (p : ↥P) : p.val.2 ⊆ R ∧ p.val.2.card = r :=
    mem_powersetCard.mp (mem_product.mp p.property).2
  have winj : Function.Injective w := by
    intro p q he
    apply Subtype.ext
    apply Prod.ext
    · apply Finset.ext
      intro i
      by_cases hi : i ∈ T
      · have h := congrFun he i
        simp only [w, if_pos hi] at h
        by_cases hp : i ∈ p.val.1 <;> by_cases hq : i ∈ q.val.1 <;>
          simp [hp, hq] at h ⊢
      have hp : i ∉ p.val.1 := fun h => hi (first p h)
      have hq : i ∉ q.val.1 := fun h => hi (first q h)
      simp [hp, hq]
    · apply Finset.ext
      intro i
      by_cases hi : i ∈ T
      · have hp : i ∉ p.val.2 := fun h => (mem_sdiff.mp ((second p).1 h)).2 hi
        have hq : i ∉ q.val.2 := fun h => (mem_sdiff.mp ((second q).1 h)).2 hi
        simp [hp, hq]
      have h := congrFun he i
      simp only [w, if_neg hi] at h
      by_cases hp : i ∈ p.val.2 <;> by_cases hq : i ∈ q.val.2 <;>
        simp [hp, hq] at h ⊢
  letI := Fintype.ofFinite ((Fin m → K) ⧸ V)
  have hcard : Fintype.card ((Fin m → K) ⧸ V) < Fintype.card ↥P := by
    rw [Module.card_eq_pow_finrank («K» := K), ZMod.card, hP]
    have h := V.finrank_quotient_add_finrank
    rw [finrank_pi, Fintype.card_fin] at h
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hb
  obtain ⟨p, q, hpq, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p => V.mkQ (w p)) hcard
  refine ⟨w p - w q, (Submodule.Quotient.eq V).mp he, sub_ne_zero.mpr (winj.ne hpq), ?_⟩
  have hsub : (univ.filter fun i => (w p - w q) i ≠ 0) ⊆ T ∪ (p.val.2 ∪ q.val.2) := by
    intro i hi
    by_contra hn
    simp only [mem_union, not_or] at hn
    apply (mem_filter.mp hi).2
    simp [w, hn.1, hn.2.1, hn.2.2]
  have h₁ := card_le_card hsub
  have h₂ := card_union_le T (p.val.2 ∪ q.val.2)
  have h₃ := card_union_le p.val.2 q.val.2
  rw [hT] at h₂
  rw [(second p).2, (second q).2] at h₃
  omega

#print axioms light_word_ball

end BinaryAnchor
