import BinaryWitnessBasis

/-!
# Products of two sums of powers in a binary field

An output table records the values of linear functionals on the powers of a.
Only the entries up to twice the largest input exponent are needed. A relation
with four terms on the right extends the table beyond the power basis.
-/

namespace BinarySubrank

variable {L : Type} [Field L] [Algebra (ZMod 2) L]

def pairSum (w : ℕ → ZMod 2) (s t : List ℕ) : ZMod 2 :=
  (s.map fun i => (t.map fun j => w (i+j)).sum).sum

theorem common_of_table {r b : ℕ}
    (a : L) (s : Fin r → List ℕ) (w : Fin r → ℕ → ZMod 2)
    (D : Fin r → L →ₗ[ZMod 2] ZMod 2)
    (hD : ∀ k n, n ≤ 2*b → D k (a ^ n) = w k n)
    (hb : ∀ i, ∀ n ∈ s i, n ≤ b)
    (hp : ∀ i j k : Fin r, pairSum (w k) (s i) (s j) =
      if i = j ∧ j = k then 1 else 0) :
    ∃ (x : Fin r → L) (D : Fin r → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0 := by
  refine ⟨fun i => ((s i).map fun n => a ^ n).sum, D, ?_⟩
  intro i j k
  rw [← hp, ← List.sum_map_mul_right, map_list_sum]
  simp only [pairSum, List.map_map, Function.comp_def, ← List.sum_map_mul_left,
    map_list_sum, ← pow_add]
  refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  exact hD k (n+m) (by rw [two_mul]; exact Nat.add_le_add (hb i n hn) (hb j m hm))

theorem read_four_terms {d u v z N r : ℕ} {a : L}
    {w : Fin r → ℕ → ZMod 2} {D : Fin r → L →ₗ[ZMod 2] ZMod 2}
    (ha : a^d = a^u + a^v + a^z + 1) (hu : u < d) (hv : v < d) (hz : z < d)
    (hD : ∀ k n, n < d → D k (a^n) = w k n)
    (hw : ∀ (k : Fin r) (j : Fin (N + 1 - d)),
      w k (u+j.val) + w k (v+j.val) + w k (z+j.val) + w k j.val = w k (d+j.val)) :
    ∀ k n, n ≤ N → D k (a^n) = w k n := by
  intro k n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n < d
    · exact hD k n he
    let j := n - d
    have hj : n = d + j := (Nat.add_sub_of_le (Nat.le_of_not_gt he)).symm
    rw [hj, pow_add, ha, add_mul, add_mul, add_mul, one_mul,
      ← pow_add, ← pow_add, ← pow_add, map_add, map_add, map_add,
      ih (u+j) (by omega) (by omega), ih (v+j) (by omega) (by omega),
      ih (z+j) (by omega) (by omega), ih j (by omega) (by omega)]
    exact hw k ⟨j, by omega⟩

#print axioms common_of_table
#print axioms read_four_terms

end BinarySubrank
