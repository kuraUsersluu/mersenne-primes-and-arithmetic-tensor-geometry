import AnchorCode

/-!
# Two explicit tradeoffs between length and weight

The binomial comparisons are made after multiplying through by the
small factorial. The kernel evaluates at most 125 factors in either
product and does not expand Pascal's recursion for the binomial.
-/

namespace BinaryAnchor

open Module Finset
local notation "K" => ZMod 2

private theorem block_of_product (a b l : ℕ)
    (h : Nat.factorial l * 2^b ≤ Nat.descFactorial a l) :
    2^b ≤ Nat.choose a l := by
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos l)

theorem block_238 : 2^85 ≤ Nat.choose 238 17 :=
  block_of_product 238 85 17 (by decide)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem block_1800 : 2^650 ≤ Nat.choose 1800 125 :=
  block_of_product 1800 650 125 (by decide)

variable {m c : ℕ}

theorem light_word_238 (V : Submodule K (Fin m → K))
    (hm : 14*c+5 ≤ 5*m) (hd : m ≤ finrank K V + c) :
    ∃ v ∈ V, v ≠ 0 ∧ 5*(univ.filter fun i => v i ≠ 0).card ≤ 2*c+257 := by
  obtain ⟨v, hv, hn, hs⟩ := light_word_block V 238 85 17 (by decide)
    block_238 (by omega) hd
  exact ⟨v, hv, hn, by omega⟩

theorem light_word_1800 (V : Submodule K (Fin m → K))
    (hm : 36*c+13 ≤ 13*m) (hd : m ≤ finrank K V + c) :
    ∃ v ∈ V, v ≠ 0 ∧ 13*(univ.filter fun i => v i ≠ 0).card ≤ 5*c+5205 := by
  obtain ⟨v, hv, hn, hs⟩ := light_word_block V 1800 650 125 (by decide)
    block_1800 (by omega) hd
  exact ⟨v, hv, hn, by omega⟩

#print axioms block_238
#print axioms block_1800
#print axioms light_word_238
#print axioms light_word_1800

end BinaryAnchor
