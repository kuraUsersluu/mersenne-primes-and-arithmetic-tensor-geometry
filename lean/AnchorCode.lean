import AnchorCodeBall
import AnchorCodeBlocks

/-!
# Short words at an anchor

The bound 2s ≤ c+3 holds at every length m ≥ 3c+3. The block
version gives a tunable asymptotic bound for larger dimensions.
-/

namespace BinaryAnchor

open Module Finset
local notation "K" => ZMod 2

variable {m c : ℕ}

theorem light_word (V : Submodule K (Fin m → K))
    (hm : 3*c+3 ≤ m) (hd : m ≤ finrank K V + c) :
    ∃ v ∈ V, v ≠ 0 ∧ 2 * (univ.filter fun i => v i ≠ 0).card ≤ c+3 := by
  obtain ⟨k, r, hk, hr, h⟩ := Code.counts hm
  obtain ⟨v, hv, hne, hw⟩ := light_word_ball V k r hk h hd
  exact ⟨v, hv, hne, by omega⟩

theorem light_word_block (V : Submodule K (Fin m → K)) (a b l : ℕ)
    (_hb : 0 < b) (hblk : 2 ^ b ≤ Nat.choose a l)
    (hm : a*(c/b) + c%b + 1 ≤ m) (hd : m ≤ finrank K V + c) :
    ∃ v ∈ V, v ≠ 0 ∧ (univ.filter fun i => v i ≠ 0).card ≤ 2*l*(c/b) + c%b + 1 := by
  let r := c / b
  let j := c % b
  have hc : j + b*r = c := Nat.mod_add_div c b
  change a*r + j + 1 ≤ m at hm
  have h := Code.copies a b l hblk r
  have hchoose : 2^(b*r) ≤ Nat.choose (m-(j+1)) (l*r) :=
    h.trans (Nat.choose_le_choose _ (by omega))
  have hcount : 2^c < 2^(j+1) * Nat.choose (m-(j+1)) (l*r) := by
    calc
      2^c < 2^(c+1) := by
        rw [pow_succ]
        have hp : 0 < 2^c := Nat.pow_pos (by decide)
        omega
      _ = 2^(j+1) * 2^(b*r) := by rw [← pow_add, show j+1+b*r = c+1 by omega]
      _ ≤ _ := Nat.mul_le_mul_left _ hchoose
  obtain ⟨v, hv, hne, hw⟩ := light_word_ball V (j+1) (l*r) (by omega) hcount hd
  refine ⟨v, hv, hne, ?_⟩
  rw [mul_assoc]
  change _ ≤ 2*(l*r)+j+1
  omega

#print axioms light_word
#print axioms light_word_block

end BinaryAnchor
