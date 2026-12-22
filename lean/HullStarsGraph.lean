import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Relations among the star and clique labelings

The center c i = i represents the clique off i. A different center
represents the star at c i with edge i, c i removed. If the latter
centers are distinct, every relation on these labelings has constant
coefficients. The proof only uses n ≥ 7.
-/

namespace BinaryHull.Stars

open Finset

local notation "K" => ZMod 2
variable {n : ℕ}

def value (c : Fin n → Fin n) (i r s : Fin n) : K :=
  if i = r ∨ i = s then 0 else if c i = i ∨ c i = r ∨ c i = s then 1 else 0

def Distinct (c : Fin n → Fin n) : Prop :=
  ∀ i j, c i ≠ i → c j ≠ j → c i = c j → i = j

private theorem twice (a : K) : a + a = 0 := by revert a; decide

private theorem value_sum (c : Fin n → Fin n) (a : Fin n → K)
    (i r s : Fin n) (hrs : r ≠ s) :
    a i * value c i r s =
      (if c i = i then a i else 0) +
      (if c i = r then a i else 0) +
      (if c i = s then a i else 0) +
      (if i = r then (if c r = s then a r else 0) else 0) +
      (if i = s then (if c s = r then a s else 0) else 0) := by
  by_cases hir : i = r
  · subst i
    by_cases h : c r = r
    · simp [value, hrs, h, twice]
    by_cases h' : c r = s <;> simp [value, hrs, h, h', twice]
  by_cases his : i = s
  · subst i
    by_cases h : c s = s
    · simp [value, hrs.symm, h, twice]
    by_cases h' : c s = r <;> simp [value, hrs.symm, hrs, h, h', twice]
  by_cases h : c i = i
  · simp [value, hir, his, h]
  by_cases h' : c i = r
  · simp [value, hir, his, h', hrs, Ne.symm hir]
  by_cases h'' : c i = s <;> simp [value, hir, his, h, h', h'', hrs.symm, Ne.symm his]

variable {c : Fin n → Fin n}

theorem predecessor (hc : Distinct c) (r : Fin n) :
    ∃ e, ∀ i, i ≠ r → i ≠ e → c i ≠ r := by
  by_cases h : ∃ i, c i = r ∧ i ≠ r
  · obtain ⟨e, he, her⟩ := h
    refine ⟨e, ?_⟩
    intro i hir hie hi
    apply hie
    exact hc i e (hi ▸ hir.symm) (he ▸ her.symm) (hi.trans he.symm)
  exact ⟨r, fun i hir _ hi => h ⟨i, hi, hir⟩⟩

/-- Find a common non-neighbor of two given indices. -/
private theorem avoid (hn : 7 ≤ n) (hc : Distinct c) (r s : Fin n) :
    ∃ t, r ≠ t ∧ s ≠ t ∧ c r ≠ t ∧ c s ≠ t ∧ c t ≠ r ∧ c t ≠ s := by
  obtain ⟨e, he⟩ := predecessor hc r
  obtain ⟨f, hf⟩ := predecessor hc s
  let T : Finset (Fin n) := {r, s, c r, c s, e, f}
  have ht : T.card ≤ 6 := by
    suffices aux : ∀ (u v w x y z : Fin n), ({u,v,w,x,y,z} : Finset (Fin n)).card ≤ 6 from
      aux _ _ _ _ _ _
    intro u v w x y z
    have a := card_insert_le u {v,w,x,y,z}
    have b := card_insert_le v {w,x,y,z}
    have d := card_insert_le w {x,y,z}
    have g := card_insert_le x {y,z}
    have h := card_insert_le y {z}
    rw [card_singleton] at h
    omega
  have hlt : T.card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, _, h⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [T, mem_insert, mem_singleton, not_or] at h
  obtain ⟨hr, hs, hcr, hcs, hte, htf⟩ := h
  exact ⟨t, Ne.symm hr, Ne.symm hs, Ne.symm hcr, Ne.symm hcs, he t hr hte, hf t hs htf⟩

/-- Restrict a relation to the edges. Its coefficients must be constant. -/
theorem weights_constant (hn : 7 ≤ n) (hc : Distinct c) (a : Fin n → K)
    (ha : ∀ r s, r ≠ s → ∑ i, a i * value c i r s = 0) :
    ∀ r s, a r = a s := by
  let C : K := ∑ i, if c i = i then a i else 0
  let Q : Fin n → K := fun r => ∑ i, if c i = r then a i else 0
  have hsum (r s : Fin n) (hrs : r ≠ s) :
      C + Q r + Q s + (if c r = s then a r else 0) + (if c s = r then a s else 0) = 0 := by
    have he := ha r s hrs
    simp_rw [fun i => value_sum c a i r s hrs] at he
    simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, C, Q] using he
  have hq (r s : Fin n) : Q r = Q s := by
    obtain ⟨t, hrt, hst, hur, hus, htr, hts⟩ := avoid hn hc r s
    have hr := hsum r t hrt
    have hs := hsum s t hst
    rw [if_neg hur, if_neg htr, add_zero, add_zero] at hr
    rw [if_neg hus, if_neg hts, add_zero, add_zero] at hs
    exact add_left_cancel (add_right_cancel (hr.trans hs.symm))
  have hz : C = 0 := by
    let r : Fin n := ⟨0, by omega⟩
    obtain ⟨t, hrt, _, hur, _, htr, _⟩ := avoid hn hc r r
    have h := hsum r t hrt
    rwa [if_neg hur, if_neg htr, add_zero, add_zero, hq r t, add_assoc, twice, add_zero] at h
  have hsym (r s : Fin n) :
      (if c r = s then a r else 0) = (if c s = r then a s else 0) := by
    by_cases hrs : r = s
    · rw [hrs]
    have h := hsum r s hrs
    rw [hz, zero_add, hq r s, twice, zero_add] at h
    exact add_right_cancel (h.trans (twice _).symm)
  have hfix (r : Fin n) : a r = Q r := by
    unfold Q
    simp_rw [fun i => (hsym r i).symm]
    simp
  exact fun r s => (hfix r).trans ((hq r s).trans (hfix s).symm)

/-- At a suitable pair of vertices all but two labelings have a
constant difference between their evaluations on incident edges. -/
theorem good_pair (hn : 7 ≤ n) (hc : Distinct c) :
    ∃ a b e, a ≠ b ∧ ∀ i, i ≠ b → i ≠ e →
      ∀ d, d ≠ a → d ≠ b →
      value c i a d - value c i b d = (if i = a then -(1 : K) else 0) := by
  have hpair : ∃ a b : Fin n, a ≠ b ∧ (c a = b ∨ ∀ i, c i = i) := by
    by_cases h : ∃ i, c i ≠ i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, c i, hi.symm, Or.inl rfl⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, Or.inr (fun i =>
      Classical.byContradiction fun hi => h ⟨i, hi⟩)⟩
  obtain ⟨a, b, hab, hp⟩ := hpair
  obtain ⟨e, he⟩ := predecessor hc a
  refine ⟨a, b, e, hab, ?_⟩
  intro i hib hie d hda hdb
  by_cases hia : i = a
  · subst i
    rcases hp with h | h <;> simp [value, hab, hda.symm, h]
  have hca := he i hia hie
  have hcb : c i ≠ b := by
    rcases hp with h | h
    · intro hi
      exact hia (hc i a (fun e => hib (e.symm.trans hi))
        (fun e => hab (e.symm.trans h)) (hi.trans h.symm))
    rwa [h]
  simp [value, hia, hib, hca, hcb]

#print axioms weights_constant
#print axioms good_pair

end BinaryHull.Stars
