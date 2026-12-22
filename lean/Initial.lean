import Segments

/-!
# From counts and positive tests to an exact list

The list theorem is an implication. Its two input proofs are generated
from Segments.checked and Steps.finish, respectively, by intervals.py.
The small cases here use no external data. Index 2 is outside the list.
-/
namespace Initial
open Zhou Segments

private theorem reverse_subset {xs ys : List Nat} (hd : xs.Nodup)
    (hsub : xs ⊆ ys) (hlen : xs.length = ys.length) : ys ⊆ xs := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst ys
    exact List.Subset.refl _
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.cons_subset.mp hsub
    have hne := (List.nodup_cons.mp hd).1
    have ht' : xs ⊆ ys.erase x := by
      intro p hp
      have h : p ≠ x := fun he => hne (he ▸ hp)
      exact (List.mem_erase_of_ne h).mpr (ht hp)
    have hn : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hx, ← hlen, List.length_cons]
      omega
    intro p hp
    by_cases he : p = x
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih (List.nodup_cons.mp hd).2 ht' hn
        ((List.mem_erase_of_ne he).mpr hp)))

def small : List Nat := [3,5,7,13,17,19,31,61,89,107,127]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem first (p : Nat) (hl : 3 ≤ p) (hu : p < 257) :
    hit p = true ↔ p ∈ small := by
  have h : ∀ j : Fin 257, 3 ≤ j.val → (Early.test j.val = true ↔ j.val ∈ small) := by
    decide +kernel
  rw [Early.hit_eq_test hl]
  exact h ⟨p,hu⟩ hl

/-- Membership and count information refer to exactly the same interval. -/
theorem exact_segment {a n : Nat} {ps : List Nat}
    (hd : ps.Nodup) (hb : ∀ p ∈ ps, a ≤ p ∧ p < a+n)
    (hc : seg a n = ps.length) (hp : ps.countP hit = ps.length) (p : Nat) :
    (a ≤ p ∧ p < a+n ∧ hit p = true) ↔ p ∈ ps := by
  have ht := List.countP_eq_length.mp hp
  have sub : ps ⊆ (List.range' a n).filter hit := by
    intro r hr
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (hb r hr), ht r hr⟩
  unfold seg at hc
  rw [List.countP_eq_length_filter] at hc
  constructor
  · rintro ⟨hl, hu, h⟩
    exact reverse_subset hd sub hc.symm
      (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl,hu⟩,h⟩)
  · intro h
    exact ⟨(hb p h).1, (hb p h).2, ht p h⟩

theorem full_list {n : Nat} {ps : List Nat}
    (hd : ps.Nodup) (hb : ∀ p ∈ ps, 257 ≤ p ∧ p < 257+n)
    (hc : seg 257 n = ps.length) (hp : ps.countP hit = ps.length) (p : Nat) :
    (3 ≤ p ∧ p < 257+n ∧ hit p = true) ↔ p ∈ small ++ ps := by
  rw [List.mem_append, ← exact_segment hd hb hc hp p]
  have hs : p ∈ small → 3 ≤ p ∧ p < 257 :=
    (show ∀ j ∈ small, 3 ≤ j ∧ j < 257 by decide) p
  constructor
  · rintro ⟨hl,hu,h⟩
    by_cases h' : p < 257
    · exact Or.inl ((first p hl h').mp h)
    · exact Or.inr ⟨by omega,hu,h⟩
  · rintro (h|⟨hl, hu, h⟩)
    · obtain ⟨hl,hu⟩ := hs h
      exact ⟨hl,by omega,(first p hl hu).mpr h⟩
    · exact ⟨by omega,hu,h⟩

/-- Join the two adjacent portions on opposite sides of 65536. -/
theorem across_endpoint {n c : Nat} (h : seg 257 65279 = 15)
    (h' : seg 65537 n = c) : seg 257 (65280+n) = 15+c := by
  have hz : seg 65536 1 = 0 := by
    rw [seg, List.range'_succ, List.range'_zero, List.countP_cons,
      show hit 65536 = false from right_endpoint 3]
    rfl
  exact @join 257 65280 n 15 c (@join 257 65279 1 15 0 h hz) h'

#print axioms exact_segment
#print axioms full_list
#print axioms across_endpoint
end Initial
