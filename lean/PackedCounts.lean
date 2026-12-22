import Std

/-!
Recovering several integers and the remaining quotient from a Walsh
coefficient. In a list of pairs (w,a) the entry a occupies w binary digits,
starting just above the preceding entries. The last coefficient may have
any additional multiple of 2^width. The suffix balancing inequality is
used when allocating counts from the next block.
-/
namespace PackedCounts

def width : List (Nat × Nat) → Nat
  | [] => 0
  | (w,_) :: xs => w + width xs

def word : List (Nat × Nat) → Nat
  | [] => 0
  | (w,a) :: xs => a + 2^w * word xs

def decode : List Nat → Nat → List Nat × Nat
  | [], v => ([],v)
  | w :: ws, v =>
    let rest := decode ws (v / 2^w)
    (v % 2^w :: rest.1, rest.2)

def fits (xs : List (Nat × Nat)) := ∀ p ∈ xs, p.2 < 2^p.1

theorem word_lt (xs : List (Nat × Nat)) (h : fits xs) : word xs < 2^width xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨w,a⟩
    have ha : a < 2^w := h (w,a) (by simp)
    have hh := ih (fun p hp => h p (by simp [hp]))
    rw [word, width, Nat.pow_add]
    have ht := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at ht
    omega

theorem low_digits (xs : List (Nat × Nat)) (h : fits xs) (v : Nat) :
    (word xs + 2^width xs * v) % 2^width xs = word xs ∧
    (word xs + 2^width xs * v) / 2^width xs = v := by
  have hl := word_lt xs h
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem unpack (xs : List (Nat × Nat)) (h : fits xs) (v : Nat) :
    decode (xs.map Prod.fst) (word xs + 2^width xs * v) = (xs.map Prod.snd, v) := by
  induction xs with
  | nil => simp [decode,word,width]
  | cons x xs ih =>
    rcases x with ⟨w,a⟩
    have ha : a < 2^w := h (w,a) (by simp)
    specialize ih (fun p hp => h p (by simp [hp]))
    have e : word ((w,a)::xs) + 2^width ((w,a)::xs) * v =
        a + 2^w * (word xs + 2^width xs * v) := by
      rw [word, width, Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    simp only [e, List.map_cons, decode, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt ha, Nat.zero_add, ih]

/-- A smaller load receives a larger increment. -/
theorem balance_pair {a b u v w : Nat} (hab : a ≤ b) (hol : b ≤ a+w)
    (huv : v ≤ u) (hnew : u ≤ w) :
    a+u ≤ b+v+w ∧ b+v ≤ a+u+w := by omega

/-- For each block, suffixes are indexed by i. The two orders at each
step are opposite when the previous loads are unequal. -/
theorem balanced {I : Type} (load : Nat → I → Nat) (inc : Nat → I → Nat) (w : Nat)
    (start : ∀ i, load 0 i = 0)
    (step : ∀ n i, load (n+1) i = load n i + inc n i)
    (bounded : ∀ n i, inc n i ≤ w)
    (opposite : ∀ n i j, load n i < load n j → inc n j ≤ inc n i)
    (n : Nat) (i j : I) : load n i ≤ load n j + w := by
  induction n generalizing i j with
  | zero => simp [start]
  | succ n ih =>
    rw [step, step]
    by_cases h : load n i ≤ load n j
    · have := bounded n i
      omega
    · exact (balance_pair (Nat.le_of_lt (Nat.lt_of_not_ge h)) (ih i j)
        (opposite n j i (Nat.lt_of_not_ge h)) (bounded n j)).2

#print axioms word_lt
#print axioms low_digits
#print axioms unpack
#print axioms balanced
end PackedCounts
