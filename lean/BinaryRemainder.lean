import BinaryRemainderRows

/-!
# A common remainder on four binary entries is impossible

On four indices the relation (uᵢ + 1)uⱼ = T has an outgoing edge at
each vertex, at most one incoming edge and no cycle of length two.
A four-cycle is forced. Eliminating the intermediate vertex in each
half of the cycle identifies the two opposite entries.
-/

namespace BinarySubrank

open Finset

variable {J : Type} [DecidableEq J]

private theorem cycle {s : Finset J} (hs : s.card = 4) (r : J → J → Prop)
    (hout : ∀ i ∈ s, ∃ j ∈ s, i ≠ j ∧ r i j)
    (hin : ∀ i j k, r i k → r j k → i = j)
    (htwo : ∀ i j, r i j → r j i → i = j) :
    ∃ a b c d, a ≠ c ∧ r a b ∧ r b c ∧ r c d ∧ r d a := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨b,hb,hab,h₁⟩ := hout a ha
  obtain ⟨c,hc,hbc,h₂⟩ := hout b hb
  have hac : a ≠ c := by
    rintro rfl
    exact hab (htwo _ _ h₁ h₂)
  have h3 : ({a,b,c} : Finset J).card = 3 :=
    card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  obtain ⟨d,hd,hd'⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b,c} : Finset J).card <
    s.card by omega)
  simp only [mem_insert, mem_singleton, not_or] at hd'
  have hall : s = {a,b,c,d} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    rw [hs]
    exact le_of_eq (card_eq_four.mpr ⟨a,b,c,d,hab,hac,Ne.symm hd'.1,hbc,
      Ne.symm hd'.2.1,Ne.symm hd'.2.2,rfl⟩).symm
  have h₄ : r d a := by
    obtain ⟨i,hi,hdi,hdi'⟩ := hout d hd
    rw [hall] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact hdi'
    · exact (hd'.1 (hin _ _ _ hdi' h₁)).elim
    · exact (hd'.2.1 (hin _ _ _ hdi' h₂)).elim
    · exact (hdi rfl).elim
  refine ⟨a,b,c,d,hac,h₁,h₂,?_,h₄⟩
  obtain ⟨i,hi,hci,hci'⟩ := hout c hc
  rw [hall] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (hd'.2.2 (hin _ _ _ h₄ hci')).elim
  · exact (hac (hin _ _ _ h₁ hci')).elim
  · exact (hci rfl).elim
  · exact hci'

variable {L : Type} [Field L] [CharP L 2]

/-- Eliminate y from a path of two edges. -/
theorem two_steps {x y z T : L} (hxy : (x + 1) * y = T) (hyz : (y + 1) * z = T) :
    (x + 1) * z = (x + z + 1) * T := by
  have he : T * z + (x + 1) * z = (x + 1) * T := by
    calc
      _ = ((x + 1) * y + (x + 1)) * z := by rw [← add_mul, hxy]
      _ = (x + 1) * T := by rw [← hyz, ← mul_assoc (x + 1), mul_add, mul_one]
  rw [add_comm] at he
  rw [CharTwo.add_eq_iff_eq_add] at he
  rw [he, mul_comm T z, ← add_mul, add_right_comm]

/-- No common remainder T can occur in all products of distinct entries
of a binary family independent together with 1 once there are four entries. -/
theorem no_remainder [Algebra (ZMod 2) L] [Fintype J] {u : J → L}
    (hn : 4 ≤ Fintype.card J)
    (hi : LinearIndependent (ZMod 2) (fun i : Option J => i.elim (1 : L) u))
    (T : L) (h : ∀ i j, i ≠ j → ∃ a b : ZMod 2,
      u i * u j = a • u i + b • u j + T) : False := by
  obtain ⟨s,_,hs⟩ := le_card_iff_exists_subset_card.mp
    (show 4 ≤ (univ : Finset J).card by rwa [card_univ])
  let r (i j : J) := (u i + 1) * u j = T
  have hin (i j k : J) (h₁ : r i k) (h₂ : r j k) : i = j := by
    apply entry_injective hi
    exact add_right_cancel (mul_right_cancel₀ (entry_ne_zero hi k) (h₁.trans h₂.symm))
  have htwo (i j : J) (h₁ : r i j) (h₂ : r j i) : i = j := by
    have hh := h₁.trans h₂.symm
    rw [add_mul, add_mul, one_mul, one_mul, mul_comm (u j)] at hh
    exact entry_injective hi (add_left_cancel hh).symm
  obtain ⟨a,b,c,d,hac,h₁,h₂,h₃,h₄⟩ := cycle hs r
    (fun i hm => row_successor hs hi i hm (h i)) hin htwo
  have he := two_steps h₁ h₂
  rw [add_comm (u a) (u c), ← two_steps h₃ h₄, add_mul, add_mul, one_mul,
    one_mul, mul_comm (u c)] at he
  exact hac (entry_injective hi (add_left_cancel he).symm)

#print axioms two_steps
#print axioms no_remainder

end BinarySubrank
