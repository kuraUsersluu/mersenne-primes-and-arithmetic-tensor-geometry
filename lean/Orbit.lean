import Mask

/-!
One gcd for the entire interval, with no restriction on the ratio of endpoints.
The size of the integers in the polynomial recurrence grows doubly exponentially.
-/
namespace Orbit
open ProductCount QuadraticLL

def v : Nat → Nat
  | 0 => 2
  | i+1 => 2*v i ^ 2 - 1

theorem s_eq (i : Nat) : s i = 2*v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [v,s,ih,Nat.mul_pow,Nat.mul_sub]
    omega

theorem v_ge (i : Nat) : 2 ≤ v i := by
  have hs := (Batch.s_mod_three s rfl (fun _ => rfl) i).1
  rw [s_eq] at hs
  omega

/-- The paper's v_d = s_{d-2}/2. -/
def x (d : Nat) := v (d-2)

theorem next {d : Nat} (hd : 3 ≤ d) : x (d+1) = 2*x d ^ 2 - 1 := by
  unfold x
  rw [show d+1-2 = d-2+1 by omega,v]

theorem odd {d : Nat} (hd : 3 ≤ d) : x d % 2 = 1 := by
  have ht := v_ge (d-3)
  have ht' : 4 ≤ v (d-3)^2 := Nat.pow_le_pow_left ht 2
  unfold x
  rw [show d-2 = d-3+1 by omega,v]
  omega

theorem two_coprime (n : Nat) (ho : n % 2 = 1) : Nat.Coprime n 2 := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,ho]
  decide

theorem square_gcd {d : Nat} (hd : 3 ≤ d) :
    Nat.gcd (M d) (x d ^ 2) = if Zhou.hit d then M d else 1 := by
  by_cases hh : Zhou.hit d = true
  · rw [if_pos hh]
    have hv := primeMersenne hd ((Batch.hit_prime d).mp hh)
    rw [s_eq] at hv
    have ht := Nat.pow_dvd_pow 2 (show 1 ≤ d by omega)
    have ht' := Nat.mod_eq_zero_of_dvd ht
    have h0 := Nat.two_pow_pos d
    have hc := two_coprime (M d) (by unfold M; omega)
    exact Nat.gcd_eq_left (Nat.dvd_trans (hc.dvd_of_dvd_mul_left hv)
      (by rw [Nat.pow_two]; exact Nat.dvd_mul_right (x d) (x d)))
  · rw [if_neg hh]
    have hc := Batch.miss_coprime s rfl (fun _ => rfl) primeDivisor
        (A:=d) (n:=d) (d:=d) hd (by omega) (by omega) (by omega)
        (Bool.eq_false_iff.mpr hh)
    rw [s_eq] at hc
    exact (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left (x d) 2) hc).pow_right 2

theorem factor {t : Nat} (ht : 1 ≤ t) :
    (2*t-1)^2-1 = 4*((t-1)*t) := by
  have he : 2*t-1 = 2*(t-1)+1 := by omega
  rw [he]
  have e : (2*(t-1)+1)^2 = 4*((t-1)*((t-1)+1))+1 := by grind
  rw [e,Nat.sub_add_cancel ht,Nat.add_sub_cancel]

def step (v w m : Nat) := v^2*w+(v^2-1)*m

theorem move {v w m : Nat} (hv : 2 ≤ v) (vo : v % 2 = 1) (wo : w % 2 = 1) :
    Nat.gcd (step v w m) ((2*v^2-1)^2-1) =
    Nat.gcd w (v^2-1) * Nat.gcd m (v^2) := by
  have hv' : 4 ≤ v^2 := Nat.pow_le_pow_left hv 2
  have vt : v^2 % 2 = 1 := by rw [Nat.pow_mod,vo]
  have wc : Nat.Coprime (step v w m) 4 := by
    have wo' : step v w m % 2 = 1 := by
      unfold step
      rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (v^2-1),vt,wo,show (v^2-1)%2=0 by omega]
      simp
    exact (two_coprime _ wo').pow_right 2
  have hc : Nat.Coprime (v^2-1) (v^2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.gcd_eq_one_iff.mpr
    intro q hq hq'
    have h := Nat.dvd_sub hq' hq
    rw [show v^2-(v^2-1)=1 by omega] at h
    exact Nat.dvd_one.mp h
  rw [factor (by omega),wc.symm.gcd_mul_left_cancel_right,hc.gcd_mul]
  unfold step
  rw [Nat.gcd_add_mul_left_left,hc.symm.gcd_mul_left_cancel,
    Nat.gcd_mul_left_add_left,hc.gcd_mul_left_cancel]

def W (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => step (x (a+n)) (W a n) (M (a+n))

def G (a n : Nat) := Nat.gcd (W a n) (x (a+n)^2 - 1)

theorem Wodd (a n : Nat) (ha : 3 ≤ a) : W a n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have vt : x (a+n)^2 % 2 = 1 := by rw [Nat.pow_mod,odd (by omega)]
    rw [W,step,Nat.add_mod,Nat.mul_mod,Nat.mul_mod (x (a+n)^2-1),vt,ih,
        show (x (a+n)^2-1)%2=0 by omega]
    simp

theorem jump (a n : Nat) (ha : 3 ≤ a) :
    G a (n+1) = G a n * (if Zhou.hit (a+n) then M (a+n) else 1) := by
  have hn : 3 ≤ a+n := by omega
  unfold G
  rw [W, ← Nat.add_assoc, next hn,move (v:=x (a+n)) (v_ge _) (odd hn) (Wodd a n ha),square_gcd hn]

theorem interval (a n : Nat) (ha : 3 ≤ a) :
    G a n = R ((List.range' a n).filter Zhou.hit) := by
  induction n with
  | zero => simp [G,W,R]
  | succ n ih =>
    rw [jump a n ha, ih,List.range'_concat,List.filter_append,Dyadic.R_append,Nat.one_mul]
    cases h : Zhou.hit (a+n) <;> simp [h,R]

theorem block (n : Nat) :
    G (Zhou.Y n + 1) (Zhou.Y (n+1) - (Zhou.Y n + 1)) =
    R ((Zhou.block n).filter Zhou.hit) := by
  have h : 2 ≤ Zhou.Y n := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (Nat.two_pow_pos n)
  exact interval _ _ (by omega)

theorem block_four : G 65537 4294901759 = Dyadic.totalProduct ZhouProduct.G 16 16 := by
  rw [Dyadic.R_hits ZhouProduct.G ZhouProduct.extract _ _ (by decide)]
  rw [interval _ _ (by decide)]
  unfold Dyadic.hits
  have hb : Zhou.hit 65536 = false := Zhou.right_endpoint 3
  change _ = R ((List.range' 65536 (4294901759+1)).filter Zhou.hit)
  rw [List.range'_succ (s:=65536) (n:=4294901759),List.filter_cons_of_neg (by simp [hb])]

#print axioms jump
#print axioms interval
#print axioms block
#print axioms block_four

#print axioms square_gcd
#print axioms move
end Orbit
