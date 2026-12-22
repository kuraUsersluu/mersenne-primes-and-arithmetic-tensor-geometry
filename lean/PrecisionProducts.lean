import PowerSamples

/-!
# Agreement of binary power sums

A retained order gives an exact evaluation. Each factor of order
j contributes at least min(i,j) matching low bits at every order i.
-/

namespace PrecisionProducts
open PowerMoments

abbrev Data := List (Nat × Nat)

def orders : Nat → List Nat
  | 0 => []
  | m+1 => (m+1) :: orders m

theorem mem_order {i m : Nat} : i ∈ orders m ↔ 1 ≤ i ∧ i ≤ m := by
  induction m with
  | zero => simp [orders]; omega
  | succ m ih => rw [orders,List.mem_cons,ih]; omega

def gain (is : List Nat) (i : Nat) := (is.map (fun j => min j i)).sum

theorem divides {i j : Nat} (h : i ≤ j) : (2:Int)^i ∣ (2:Int)^j := by
  exact ⟨2^(j-i),by rw [← Int.pow_add,Nat.add_sub_of_le h]⟩

def Agree (is : List Nat) (xs ys : Data) (i : Nat) : Prop :=
  if i ∈ is then moment xs i = moment ys i else
    (2:Int)^(gain is i) ∣ (moment xs i:Int) - (moment ys i:Int)

instance (is : List Nat) (xs ys : Data) (i : Nat) :
    Decidable (Agree is xs ys i) := by unfold Agree; infer_instance

theorem residue (xs : Data) (i : Nat) :
    (2:Int)^i ∣ (moment xs i:Int) - (ones xs:Int) := by
  induction xs with
  | nil => simp [ones,moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [moment,ones,Int.natCast_add,Int.natCast_add,Int.natCast_mul,
        Int.natCast_pow,Int.natCast_pow]
    by_cases hr : r = 0
    · rw [hr,if_pos rfl,Int.pow_zero,Int.one_pow,Int.mul_one]
      rwa [show (b:Int) + (moment xs i:Int) - ((b:Int)+(ones xs:Int)) =
        (moment xs i:Int) - ones xs by omega]
    rw [if_neg hr, Int.natCast_zero, Int.zero_add,Int.add_sub_assoc, ← Int.pow_mul]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right
      (divides (by simpa using Nat.mul_le_mul_right i (show 1 ≤ r by omega) : i ≤ r*i))) ih

theorem gain_le (is : List Nat) (i : Nat) : gain is i ≤ is.sum := by
  induction is with
  | nil => exact Nat.le_refl 0
  | cons j js ih =>
    simp only [gain,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem step (j : Nat) (is : List Nat) (xs ys : Data) (i : Nat)
    (ha : Agree is xs ys i) :
    Agree (j::is) (copies (2^j) xs ++ double ys) (copies (2^j) ys ++ double xs) i := by
  simp only [Agree,List.mem_cons,moment_append,moment_copies,moment_double] at ha ⊢
  by_cases hj : i = j
  · subst i
    rw [if_pos (Or.inl rfl),Nat.add_comm]
  by_cases hi : i ∈ is
  · rw [if_pos hi] at ha
    rw [if_pos (Or.inr hi),ha]
  rw [if_neg hi] at ha
  rw [if_neg (not_or.mpr ⟨hj,hi⟩),gain,List.map_cons,List.sum_cons,Int.pow_add]
  have hc := Int.dvd_sub (divides (Nat.min_le_left j i)) (divides (Nat.min_le_right j i))
  have hh := Int.mul_dvd_mul hc ha
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
  rw [show (2:Int)^j * (moment xs i:Int) + 2^i * (moment ys i:Int) -
        (2^j * (moment ys i:Int) + 2^i * (moment xs i:Int)) =
      (2^j - 2^i) * ((moment xs i:Int) - (moment ys i:Int)) by grind]
  exact hh

#print axioms step
end PrecisionProducts
