import BinaryTableLower
import Mathlib.Data.Nat.Lattice

/-!
# Binary subranks and least extension degrees

Every entry through degree sixteen is exact for both kinds of input,
except degree fifteen where both subranks are between six and seven.
The degree obstruction applies without a restriction on the extension degree.
-/

namespace BinarySubrank

open Module

/-- Necessary extension degree for n products, sharp for 1 ≤ n ≤ 6. -/
def degreeNeeded (n : ℕ) : ℕ :=
  if n ≤ 3 then 2*n - 1 else if n ≤ 5 then 2*n else 2*n + 1

theorem degree_bounds_iff (n d : ℕ) : degreeNeeded n ≤ d ↔ n ≤ degreeUpper d := by
  unfold degreeNeeded degreeUpper
  split_ifs <;> omega

theorem table_values :
    (List.range 16).map (fun i => degreeLower (i+1)) =
      [1,1,2,2,3,3,3,4,4,5,5,5,6,6,6,7] ∧
    (List.range 16).map (fun i => degreeUpper (i+1)) =
      [1,1,2,2,3,3,3,4,4,5,5,5,6,6,7,7] ∧
    (List.range 6).map (fun i => degreeNeeded (i+1)) = [1,3,5,8,10,13] := by
  decide

section Ranks

variable (L : Type) [Field L] [Algebra (ZMod 2) L]

/-- Ordinary subrank of multiplication over the binary field. -/
noncomputable def subrank : ℕ := sSup {n | Ordinary L n}

/-- Largest diagonal obtained by using the same map in both input slots. -/
noncomputable def commonSubrank : ℕ := sSup {n | Common L n}

variable {L} [CharP L 2] [FiniteDimensional (ZMod 2) L] {d n : ℕ}

theorem columns_degree_bound (x y : Fin n → L) (D : Fin n → L →ₗ[ZMod 2] ZMod 2)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) :
    degreeNeeded n ≤ finrank (ZMod 2) L := by
  by_cases h6 : 6 ≤ n
  · have := minimum_degree h6 x y D h
    unfold degreeNeeded
    split_ifs <;> omega
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    let e : Option (Fin m) ≃ Fin (m+1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_option, Fintype.card_fin])
    have he : OddMultiplication.Attains (ZMod 2) L m := by
      refine ⟨x ∘ e, y ∘ e, D ∘ e, ?_⟩
      intro i j k
      simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)
    have hu := OddMultiplication.upper he
    by_cases ho : finrank (ZMod 2) L = 2*m+1
    · obtain ⟨ξ⟩ := ((OddMultiplication.equality ho).mp he).2
      have hc := Fintype.card_le_of_embedding ξ
      rw [Fintype.card_fin, ZMod.card] at hc
      unfold degreeNeeded
      split_ifs <;> omega
    · unfold degreeNeeded
      split_ifs <;> omega

theorem Ordinary.degree_bound (h : Ordinary L n) :
    degreeNeeded n ≤ finrank (ZMod 2) L := by
  obtain ⟨x, y, D, hD⟩ := h.columns
  exact columns_degree_bound x y D hD

theorem Ordinary.upper (h : Ordinary L n) : n ≤ degreeUpper (finrank (ZMod 2) L) :=
  (degree_bounds_iff _ _).mp h.degree_bound

private theorem greatest_of_bound {P : ℕ → Prop} {b : ℕ} (h0 : P 0)
    (hb : ∀ n, P n → n ≤ b) : IsGreatest {n | P n} (sSup {n | P n}) := by
  have hbd : BddAbove {n | P n} := ⟨b, fun {n} hn => hb n hn⟩
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ hbd, fun _ hn => le_csSup hbd hn⟩

omit [CharP L 2] [FiniteDimensional (ZMod 2) L] in
private theorem common_zero : Common L 0 := by
  refine ⟨0, 0, ?_⟩
  intro u v
  funext i
  exact Fin.elim0 i

theorem subrank_greatest : IsGreatest {n | Ordinary L n} (subrank L) :=
  greatest_of_bound common_zero.ordinary (fun _ h => h.upper)

theorem commonSubrank_greatest : IsGreatest {n | Common L n} (commonSubrank L) :=
  greatest_of_bound common_zero (fun _ h => h.ordinary.upper)

/-- A common construction and an upper bound allowing distinct input maps. -/
theorem subrank_table (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16) :
    degreeLower d ≤ commonSubrank L ∧ commonSubrank L ≤ subrank L ∧
      subrank L ≤ degreeUpper d := by
  have hc : Common L (commonSubrank L) := commonSubrank_greatest.1
  have ho : Ordinary L (subrank L) := subrank_greatest.1
  exact ⟨commonSubrank_greatest.2 (common_table hd h16 le_rfl),
    subrank_greatest.2 hc.ordinary, hd ▸ ho.upper⟩

theorem subrank_exact (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16) (h15 : d ≠ 15) :
    subrank L = degreeUpper d ∧ commonSubrank L = degreeUpper d := by
  obtain ⟨hl, hm, hu⟩ := subrank_table hd h16
  rw [degreeLower, if_neg h15] at hl
  exact ⟨le_antisymm hu (hl.trans hm), le_antisymm (hm.trans hu) hl⟩

theorem subrank_fifteen (hd : finrank (ZMod 2) L = 15) :
    6 ≤ commonSubrank L ∧ commonSubrank L ≤ subrank L ∧ subrank L ≤ 7 :=
  subrank_table hd (by decide)

theorem attainable_table (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16)
    (h15 : d ≠ 15) (n : ℕ) :
    (Ordinary L n ↔ n ≤ degreeUpper d) ∧ (Common L n ↔ n ≤ degreeUpper d) := by
  have hc (h : n ≤ degreeUpper d) : Common L n :=
    common_table hd h16 (by rwa [degreeLower, if_neg h15])
  have ho (h : Ordinary L n) : n ≤ degreeUpper d := hd ▸ h.upper
  exact ⟨⟨ho, fun h => (hc h).ordinary⟩, ⟨fun h => ho h.ordinary, hc⟩⟩

end Ranks

section Minima

/-- Positive degrees where a diagonal of size n exists with two input maps. -/
def ordinaryDegrees (n : ℕ) : Set ℕ :=
  {d | 0 < d ∧ Ordinary (GaloisField 2 d) n}

/-- Positive degrees where a diagonal of size n exists with a common input. -/
def commonDegrees (n : ℕ) : Set ℕ :=
  {d | 0 < d ∧ Common (GaloisField 2 d) n}

variable {L E : Type} [Field L] [Algebra (ZMod 2) L] [Field E] [Algebra (ZMod 2) E]
  {d n : ℕ}

private theorem Ordinary.transport (h : Ordinary L n) (e : L ≃ₐ[ZMod 2] E) : Ordinary E n := by
  obtain ⟨X, Y, D, hD⟩ := h
  refine ⟨e.toLinearMap.comp X, e.toLinearMap.comp Y, D.comp e.symm.toLinearMap, ?_⟩
  intro u v
  change D (e.symm (e (X u) * e (Y v))) = _
  rw [← map_mul, e.symm_apply_apply, hD]

private theorem Common.transport (h : Common L n) (e : L ≃ₐ[ZMod 2] E) : Common E n := by
  obtain ⟨F, D, hD⟩ := h
  refine ⟨e.toLinearMap.comp F, D.comp e.symm.toLinearMap, ?_⟩
  intro u v
  change D (e.symm (e (F u) * e (F v))) = _
  rw [← map_mul, e.symm_apply_apply, hD]

/-- Membership in either degree set is equivalent to the corresponding
identity in any given binary extension of that degree. -/
theorem standard_model [FiniteDimensional (ZMod 2) L] (hd : finrank (ZMod 2) L = d)
    (n : ℕ) : (d ∈ ordinaryDegrees n ↔ Ordinary L n) ∧ (d ∈ commonDegrees n ↔ Common L n) := by
  letI : Finite L := Module.finite_of_finite (ZMod 2)
  let e : L ≃ₐ[ZMod 2] GaloisField 2 d :=
    GaloisField.algEquivGaloisField 2 d (by rw [← FiniteField.pow_finrank_eq_natCard 2 L, hd])
  have hp : 0 < d := by rw [← hd]; exact Module.finrank_pos
  exact ⟨⟨fun h => h.2.transport e.symm, fun h => ⟨hp, h.transport e⟩⟩,
    ⟨fun h => h.2.transport e.symm, fun h => ⟨hp, h.transport e⟩⟩⟩

private theorem common_subset (n : ℕ) : commonDegrees n ⊆ ordinaryDegrees n :=
  fun _ h => ⟨h.1, h.2.ordinary⟩

private theorem needed_le (h : d ∈ ordinaryDegrees n) : degreeNeeded n ≤ d := by
  have hu := h.2.degree_bound
  rwa [GaloisField.finrank 2 h.1.ne'] at hu

/-- Both least degrees for sizes one through six are 1, 3, 5, 8, 10, 13. -/
theorem minimum_table (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    IsLeast (ordinaryDegrees n) (degreeNeeded n) ∧
    IsLeast (commonDegrees n) (degreeNeeded n) := by
  have hd : 0 < degreeNeeded n ∧ degreeNeeded n ≤ 13 := by
    unfold degreeNeeded
    split_ifs <;> omega
  have hc : degreeNeeded n ∈ commonDegrees n := by
    refine ⟨hd.1, common_table (GaloisField.finrank 2 hd.1.ne') (by omega) ?_⟩
    rw [degreeLower, if_neg (by omega), ← degree_bounds_iff]
  exact ⟨⟨common_subset n hc, fun _ h => needed_le h⟩,
    ⟨hc, fun _ h => needed_le (common_subset n h)⟩⟩

/-- The least degrees for seven products lie in {15, 16}. The common-input
minimum is at least the ordinary minimum. -/
theorem minimum_seven :
    IsLeast (ordinaryDegrees 7) (sInf (ordinaryDegrees 7)) ∧
    IsLeast (commonDegrees 7) (sInf (commonDegrees 7)) ∧
    15 ≤ sInf (ordinaryDegrees 7) ∧
    sInf (ordinaryDegrees 7) ≤ sInf (commonDegrees 7) ∧
    sInf (commonDegrees 7) ≤ 16 := by
  have hc : 16 ∈ commonDegrees 7 :=
    ⟨by decide, common_table (GaloisField.finrank 2 (by decide : 16 ≠ 0))
      (by decide) (by decide)⟩
  have hs := common_subset 7
  have ho' := Nat.sInf_mem (show (ordinaryDegrees 7).Nonempty from ⟨16, hs hc⟩)
  have hc' := Nat.sInf_mem (show (commonDegrees 7).Nonempty from ⟨16, hc⟩)
  exact ⟨⟨ho', fun _ h => Nat.sInf_le h⟩, ⟨hc', fun _ h => Nat.sInf_le h⟩,
    needed_le ho', Nat.sInf_le (hs hc'), Nat.sInf_le hc⟩

end Minima

#print axioms degree_bounds_iff
#print axioms table_values
#print axioms columns_degree_bound
#print axioms Ordinary.degree_bound
#print axioms Ordinary.upper
#print axioms subrank_greatest
#print axioms commonSubrank_greatest
#print axioms subrank_table
#print axioms subrank_exact
#print axioms subrank_fifteen
#print axioms attainable_table
#print axioms standard_model
#print axioms minimum_table
#print axioms minimum_seven

end BinarySubrank
