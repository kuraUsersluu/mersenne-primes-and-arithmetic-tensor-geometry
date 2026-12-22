import Std

/-! The intervals in Zhou's conjecture. Indices begin at zero.
The predicate 'hit p' tests the primality of 2^p - 1 by divisibility. -/
namespace Zhou

def M (p : Nat) : Nat := 2 ^ p - 1

def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (2 ≤ d → ¬ d ∣ n))

def hit (p : Nat) : Bool := isPrime (M p)

theorem hit_iff (p : Nat) :
    hit p = true ↔ 2 ≤ M p ∧ ∀ d, d < M p → 2 ≤ d → ¬ d ∣ M p := by
  simp only [hit, isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]

def Y (j : Nat) : Nat := 2 ^ (2 ^ j)

def block (j : Nat) : List Nat :=
  List.range' (Y j + 1) (Y (j+1) - (Y j + 1))

theorem mem_block (p j : Nat) : p ∈ block j ↔ Y j < p ∧ p < Y (j+1) := by
  simp only [block, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, h, rfl⟩
    omega
  · intro h
    exact ⟨p - (Y j + 1), by omega, by omega⟩

theorem block_nodup (j : Nat) : (block j).Nodup := List.nodup_range'

def count (j : Nat) : Nat := (block j).countP hit
def target (j : Nat) : Nat := 2 ^ (j+1) - 1
def Conjecture : Prop := ∀ j, count j = target j

theorem Y_lt (j : Nat) : Y j < Y (j+1) :=
  Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (by omega))

/-- The upper endpoint is even and at least four. -/
theorem right_endpoint (j : Nat) : hit (Y (j+1)) = false := by
  have h : 2 < Y (j+1) :=
    Nat.pow_lt_pow_right (a := 2) (m := 1) (by decide)
      (Nat.one_lt_two_pow (by omega))
  have hpow : 4 < 2 ^ Y (j+1) :=
    Nat.pow_lt_pow_right (a := 2) (m := 2) (by decide) h
  have hm : 2 ^ Y (j+1) % 3 = 1 := by
    let t := 2 ^ (j+1) - 1
    have he : Y (j+1) = 2 * 2 ^ t := by
      have hx : 2 ^ (j+1) = t + 1 := (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
      unfold Y
      rw [hx, Nat.pow_succ']
    rw [he, Nat.pow_mul, Nat.pow_mod]
    change (1 : Nat) ^ (2 ^ t) % 3 = 1
    rw [Nat.one_pow]
  have hd := Nat.dvd_sub_mod (n := 3) (2 ^ Y (j+1))
  rw [hm] at hd
  apply Bool.eq_false_iff.mpr
  intro hp
  exact ((hit_iff _).mp hp).2 3 (by unfold M; omega) (by decide) hd

#print axioms hit_iff
#print axioms mem_block
#print axioms block_nodup
#print axioms Y_lt
#print axioms right_endpoint
end Zhou
