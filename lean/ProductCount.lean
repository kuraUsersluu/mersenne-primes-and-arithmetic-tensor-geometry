import Std

/-! The binary length of a product of distinct Mersenne numbers.
An increasing list represents the finite set of exponents. -/
namespace ProductCount

def M (p : Nat) := 2^p - 1

def R : List Nat → Nat
  | [] => 1
  | p :: ps => M p * R ps

def bits (x : Nat) := if x = 1 then 0 else x.log2 + 1

theorem size_bound (ps : List Nat) (k : Nat) (hs : ps.Pairwise (· < ·))
    (hk : ∀ p ∈ ps, k < p) :
    R ps ≤ 2^ps.sum ∧ 2^k * 2^ps.sum ≤ 2^ps.sum + 2^k * R ps := by
  induction ps generalizing k with
  | nil => simp [R]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    have hkp : k < p := hk _ (by simp)
    obtain ⟨hu,hl⟩ := ih p hs.2 hs.1
    have hp : 0 < 2^p := Nat.two_pow_pos _
    have he : 2^p*R ps = M p*R ps + R ps := by
      unfold M
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    rw [he] at hl
    rw [List.sum_cons, Nat.pow_add,R]
    constructor
    · have := Nat.mul_le_mul_left (2^p) hu
      omega
    · have e : 2^p * 2^ps.sum ≤ M p * R ps + 2 * 2^ps.sum := by omega
      have u := Nat.mul_le_mul_left (2^k) e
      rw [Nat.mul_add, ← Nat.mul_assoc (2^k) 2, ← Nat.pow_succ] at u
      have v := Nat.mul_le_mul_right (2^ps.sum)
        (Nat.pow_le_pow_right (show 0 < 2 by decide) hkp)
      omega

theorem bit_length (ps : List Nat) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 1 < p) : bits (R ps) = ps.sum := by
  have h := size_bound ps 1 hs hp
  cases ps with
  | nil => simp [bits,R]
  | cons p ps =>
    have h1 : 1 < p := hp p (by simp)
    have h2 : 1 < (p::ps).sum := by simp only [List.sum_cons]; omega
    have pos := Nat.two_pow_pos p
    have h3 : 2 < 2^(p::ps).sum :=
      Nat.pow_lt_pow_right (a:=2) (m:=1) (by decide) h2
    have h4 : R (p::ps) < 2^(p::ps).sum := by
      rw [R,List.sum_cons,Nat.pow_add]
      have htail := (size_bound ps p (List.pairwise_cons.mp hs).2
        (List.pairwise_cons.mp hs).1).1
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ htail)
        (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt pos (by decide)) (Nat.two_pow_pos _))
    rw [Nat.pow_one] at h
    have hr : R (p::ps) ≠ 0 := by omega
    have hne : R (p::ps) ≠ 1 := by omega
    have lt := (Nat.log2_lt hr).mpr h4
    have le : 2^((p::ps).sum-1) ≤ R (p::ps) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
      rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ (p::ps).sum)]
      omega
    have ge : ¬ Nat.log2 (R (p::ps)) < (p::ps).sum-1 :=
      fun e => Nat.not_lt_of_le le ((Nat.log2_lt hr).mp e)
    simp only [bits, if_neg hne]
    omega

#print axioms bit_length
end ProductCount
