import Std

/-!
# Coefficient bounds from two evaluations

If A(1) and A(y) vanish, the coefficient at degree j contributes
a j * (y^j-y) to their difference A(y)-y*A(1). The degree-one term
vanishes, so a positive constant requires a positive contribution in
a higher degree. A single unit in degree m cannot offset even one
negative unit above m.
-/

namespace FourWeights

private theorem single (x : Int) : [x].sum = x := by simp

private theorem monotone (y : Int) (hy : 1 ≤ y) (i k : Nat) (hi : i ≤ k) :
    y^i ≤ y^k := by
  induction k with
  | zero => rw [show i = 0 by omega]; exact Int.le_refl _
  | succ k ih =>
    by_cases he : i = k+1
    · rw [he]; exact Int.le_refl _
    have h := Int.mul_le_mul_of_nonneg_left hy (Int.pow_nonneg (m:=k) (show 0 ≤ y by omega))
    rw [Int.mul_one] at h
    rw [Int.pow_succ]
    exact Int.le_trans (ih (by omega)) h

private def diff (a : Int → Int) (y : Int) (n : Nat) :=
  ((List.range (n+1)).map (fun i : Nat => a i * y^i)).sum -
    ((List.range (n+1)).map (fun i : Nat => a i)).sum * y

private theorem start (a : Int → Int) (y : Int) :
    diff a y 0 = -((y-1)*a 0) := by
  simp [diff, Int.sub_mul, Int.mul_comm (a 0)]
  omega

private theorem step (a : Int → Int) (y : Int) (n : Nat) :
    diff a y (n+1) = diff a y n + a (n+1 : Nat) * (y^(n+1)-y) := by
  unfold diff
  rw [List.range_succ (n:=n+1),List.map_append,List.sum_append,
    List.map_append,List.sum_append,List.map_singleton,List.map_singleton,
    single,single,Int.add_mul,Int.mul_sub]
  omega

private theorem upper (a : Int → Int) (m y : Int) (hy : 2 ≤ y) (hm : 1 ≤ m)
    (hu : ∀ j : Int, 2 ≤ j → a j ≤ (if j = m then 1 else 0)) (n : Nat) :
    diff a y n ≤ -((y-1)*a 0) + (if m ≤ n then a m*(y^m.toNat-y) else 0) := by
  induction n with
  | zero =>
    rw [start,if_neg (by omega)]
    omega
  | succ n ih =>
    rw [step]
    by_cases he : (↑(n+1 : Nat) : Int) = m
    · rw [if_neg (show ¬m ≤ n by omega)] at ih
      rw [if_pos (show m ≤ (↑(n+1 : Nat) : Int) by omega), he, show m.toNat = n+1 by omega]
      omega
    have hc : a (n+1 : Nat) * (y^(n+1)-y) ≤ 0 := by
      by_cases hz : n = 0
      · rw [hz, Int.pow_one, Int.sub_self, Int.mul_zero]
        exact Int.le_refl _
      have ha := hu (n+1 : Nat) (by omega)
      rw [if_neg he] at ha
      have hp := monotone y (by omega) 1 (n+1) (by omega)
      rw [Int.pow_one] at hp
      exact Int.mul_nonpos_of_nonpos_of_nonneg ha (by omega)
    split at ih <;> split <;> omega

/-- The unique possible positive coefficient in degrees at least two
equals one and is the leading coefficient. -/
theorem top (a : Int → Int) (m y : Int) (hy : y = 2 ∨ y = 8) (hm : 1 ≤ m)
    (ha : 0 < a 0) (hu : ∀ j : Int, 2 ≤ j → a j ≤ (if j = m then 1 else 0))
    (hs : ∃ n : Nat, m ≤ n ∧ (∀ j : Int, n < j → a j = 0) ∧
      ((List.range (n+1)).map (fun i : Nat => a i)).sum = 0 ∧
      ((List.range (n+1)).map (fun i : Nat => a i * y^i)).sum = 0) :
    2 ≤ m ∧ a m = 1 ∧ (∀ j : Int, m < j → a j = 0) ∧ (y-1)*a 0 ≤ y^m.toNat-y := by
  obtain ⟨n,hn,ht,hx,hz⟩ := hs
  have hp : 2 ≤ y := by omega
  have hd : diff a y n = 0 := by simp only [diff,hz,hx,Int.zero_mul,Int.sub_zero]
  have hu' := upper a m y hp hm hu n
  rw [if_pos hn,hd] at hu'
  have hw := Int.mul_pos (show 0 < y-1 by omega) ha
  have hm' : 2 ≤ m := by
    by_cases he : m = 1
    · rw [he,show (1:Int).toNat = 1 by decide,Int.pow_one,Int.sub_self,Int.mul_zero] at hu'
      omega
    omega
  have hl : a m = 1 := by
    have hc := hu m hm'
    rw [if_pos rfl] at hc
    by_cases he : a m ≤ 0
    · have hh := monotone y (by omega) 1 m.toNat (by omega)
      rw [Int.pow_one] at hh
      have := Int.mul_nonpos_of_nonpos_of_nonneg he (show 0 ≤ y^m.toNat-y by omega)
      omega
    omega
  rw [hl, Int.one_mul] at hu'
  refine ⟨hm',hl,?_,by omega⟩
  clear hx hz hu'
  -- Remove the final zero coefficients one by one. A negative last
  -- coefficient would outweigh the entire contribution at m.
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : m = (↑(n+1 : Nat) : Int)
    · exact fun j hj => ht j (by omega)
    have hn' : m ≤ n := by omega
    have hlower := upper a m y hp hm hu n
    rw [if_pos hn',hl, Int.one_mul] at hlower
    rw [step] at hd
    have hc := hu (n+1 : Nat) (by omega)
    rw [if_neg (Ne.symm he)] at hc
    have hlast : a (n+1 : Nat) = 0 := by
      by_cases hneg : a (n+1 : Nat) ≤ -1
      · have hpow := monotone y (by omega) 1 (n+1) (by omega)
        rw [Int.pow_one] at hpow
        have hd' := Int.mul_le_mul_of_nonneg_right hneg (show 0 ≤ y^(n+1)-y by omega)
        rw [Int.neg_one_mul] at hd'
        have := monotone y (by omega) m.toNat (n+1) (by omega)
        omega
      omega
    rw [hlast, Int.zero_mul, Int.add_zero] at hd
    have ht' (j : Int) (hj : (n:Int) < j) : a j = 0 := by
      by_cases eq : j = (↑(n+1 : Nat) : Int)
      · exact eq.symm ▸ hlast
      · exact ht j (by omega)
    exact ih hn' ht' hd

/-- The coefficients below degree m-2 contribute more than
-44 * 8^(m-2), by the geometric series with ratio one eighth. -/
theorem eight (a : Int → Int) (m : Int) (hm : 5 ≤ m)
    (hneg : ∀ j : Int, -306 ≤ a j) (h1 : a m = 1) (h2 : a (m-1) = 0) (h3 : -1 ≤ a (m-2)) :
    0 < ((List.range (m.toNat+1)).map (fun i : Nat => a i * (8:Int)^i)).sum := by
  have bound (k : Nat) :
      -44 * (8:Int)^k < ((List.range k).map (fun i : Nat => a i * (8:Int)^i)).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        single, Int.pow_succ]
      have hp := Int.pow_nonneg (m:=k) (show (0:Int) ≤ 8 by decide)
      have := Int.mul_le_mul_of_nonneg_right (hneg k) hp
      omega
  -- The last three degrees contribute at least (64-1)*8^(m-2).
  let k := (m-2).toNat
  have h0 : 0 < (8:Int)^k := Int.pow_pos (by decide)
  have hb := bound k
  have hc := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt h0)
  rw [Int.neg_one_mul] at hc
  rw [show m.toNat = k+2 by unfold k; omega]
  simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, single]
  rw [show (↑(k+2 : Nat) : Int) = m by unfold k; omega,
      show (↑(k+1 : Nat) : Int) = m-1 by unfold k; omega,
      show (k:Int) = m-2 by unfold k; omega,h1,h2,
      Int.zero_mul, Int.one_mul, Int.pow_succ,Int.pow_succ]
  omega

#print axioms top
#print axioms eight

end FourWeights
