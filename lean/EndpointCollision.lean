import EndpointDyadic
import Segments

/-!
# Equal endpoint data and distinct gcd residues

The period is proved for the actual recurrence. The only computational
input to the last theorem is the count on [257,65536), checked by the
interval calculation.
-/

namespace EndpointCollision
open EndpointPeriod EndpointDyadic Zhou Segments

def same (a b m : Nat) : Prop :=
  w b % m = w a % m ∧ (Orbit.x b ^ 2 - 1) % m = (Orbit.x a ^ 2 - 1) % m ∧
    U b % m = U a % m

private theorem together {a b k j : Nat} (h : Exact a b k) (hj : j ≤ k)
    (he : b % modulus = a % modulus) :
    b % (modulus * 2^j) = a % (modulus * 2^j) := by
  have ho : modulus.Coprime 2 := by decide
  have hh := Nat.pow_dvd_pow 2 hj
  have hd := (ho.pow_right j).mul_dvd_of_dvd_of_dvd
    (PrimeArithmetic.dvd_sub_of_mod_eq he.symm) (Nat.dvd_trans hh h.2.1)
  rw [← Nat.sub_add_cancel h.1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,Nat.mod_mod]

theorem residues {j : Nat} (hj : 3 ≤ j) :
    same (Y j) (Y j ^ 2) (modulus * 2^(2*Y j-2)) := by
  have hB : 8 ≤ Y j := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show 3 ≤ 2^j from Nat.le_trans (show 3 ≤ 2^3 by decide)
      (Nat.pow_le_pow_right (show 0 < 2 by decide) hj))
  have hC := Y_lt j
  rw [Y_square] at hC
  obtain ⟨hw,hv,hu⟩ := dyadic hB hC
  obtain ⟨aw,av,au⟩ := odd_period hj
  exact ⟨together hw (by omega) aw, together hv (Nat.le_refl _) av,
    together hu (Nat.le_refl _) au⟩

theorem product_mod (ps : List Nat) (hp : ∀ p ∈ ps, 2 ≤ p) :
    ProductCount.R ps % 4 = 3^ps.length % 4 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := hp p (by simp)
    have h2 : 4 ∣ 2^p := Nat.pow_dvd_pow 2 h
    have hh := Nat.le_of_dvd (Nat.two_pow_pos _) h2
    have ht := Nat.mod_eq_zero_of_dvd h2
    have hm : ProductCount.M p % 4 = 3 := by unfold ProductCount.M; omega
    rw [ProductCount.R,Nat.mul_mod,hm,ih (fun q hq => hp q (by simp [hq])),
      List.length_cons,Nat.pow_succ, Nat.mul_comm (3^ps.length)]
    exact (Nat.mul_mod 3 (3^ps.length) 4).symm

theorem gcd_mod (d : Nat) (hd : 3 ≤ d) :
    (w d).gcd (Orbit.x d^2-1) % 4 = 3^(seg 3 (d-3)) % 4 := by
  have h : (w d).gcd (Orbit.x d^2-1) =
      ProductCount.R ((List.range' 3 (d-3)).filter hit) := by
    have := Orbit.interval 3 (d-3) (Nat.le_refl _)
    unfold Orbit.G at this
    rw [Nat.add_sub_of_le hd] at this
    exact this
  rw [h,seg,List.countP_eq_length_filter]
  apply product_mod
  intro p hp
  have := List.mem_range'_1.mp (List.mem_filter.mp hp).1
  omega

theorem odd_gcd (d : Nat) (hd : 3 ≤ d) :
    (w d).gcd (Orbit.x d^2-1) = (w d).gcd (U d) := by
  have h := Orbit.two_coprime (w d) (Orbit.Wodd 3 (d-3) (by decide))
  rw [U_factor hd,(h.pow_right _).symm.gcd_mul_left_cancel_right]

private theorem advance (j : Nat) :
    seg 3 (Y (j+1)-3) = seg 3 (Y j-3) + count j := by
  have h : 2 ≤ Y j := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.two_pow_pos j)
  have hh := Y_lt j
  by_cases hz : j = 0
  · subst j
    rfl
  have h4 : 4 ≤ Y j := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ j by omega))
  have hno : hit (Y j) = false := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    exact right_endpoint i
  unfold seg count block
  rw [show Y (j+1)-3 = (Y j-3) + (Y (j+1)-(Y j+1)+1) by omega,
      ← List.range'_append_1, List.countP_append, show 3+(Y j-3)=Y j by omega,
      List.range'_succ (s:=Y j),List.countP_cons,hno]
  simp

private theorem sum_eq {a b c d : Nat} (ha : a = b) (hc : c = d) : a+c = b+d := by
  rw [ha,hc]

theorem initial_count : seg 3 (256-3) = 11 := by
  have h0 : seg 3 (Y 0-3) = 0 := rfl
  have h1 : seg 3 (Y 1-3) = 1 :=
    (advance 0).trans (sum_eq h0 (Early.first_three 0 (by decide)))
  have h2 : seg 3 (Y 2-3) = 4 :=
    (advance 1).trans (sum_eq h1 (Early.first_three 1 (by decide)))
  exact (advance 2).trans (sum_eq h2 (Early.first_three 2 (by decide)))

def Collision : Prop :=
  same 256 65536 (modulus * 2^510) ∧ seg 3 253 = 11 ∧ seg 3 65533 = 26 ∧
    (w 256).gcd (Orbit.x 256^2-1) % 4 = 3 ∧
    (w 65536).gcd (Orbit.x 65536^2-1) % 4 = 1

set_option exponentiation.threshold 520 in
set_option maxRecDepth 3000 in
theorem collision (h : seg 257 65279 = 15) : Collision := by
  have ha := advance 3
  rw [show Y 3 = 256 by decide,show Y (3+1) = 65536 by decide] at ha
  have hc : seg 3 (65536-3) = 26 := ha.trans (sum_eq initial_count (Segments.third h))
  have hr := residues (j:=3) (by decide)
  rw [show Y 3 = 256 by decide,show (256:Nat)^2 = 65536 by decide,
      show 2*256-2 = 510 by decide] at hr
  exact ⟨hr,initial_count,hc,
    (gcd_mod 256 (by decide)).trans (congrArg (fun n => 3^n % 4) initial_count),
    (gcd_mod 65536 (by decide)).trans (congrArg (fun n => 3^n % 4) hc)⟩

#print axioms residues
#print axioms product_mod
#print axioms gcd_mod
#print axioms odd_gcd
#print axioms initial_count
#print axioms collision
end EndpointCollision
