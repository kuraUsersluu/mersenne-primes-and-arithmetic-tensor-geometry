import RestartPeriod
import EndpointCollision

/-!
# Endpoint residues after restarting at 65537

Every endpoint at least 85936 in the residue class of 2^32 modulo
360 gives the same three residues. Two endpoints in that class enclose
just one hit. The small calculation for this difference of counts
requires only the tests left over on [85936,86296).
-/

namespace Restart
open RestartPeriod EndpointDyadic Segments

def modulus := EndpointPeriod.modulus
abbrev U := EndpointPeriod.U

def same (a b m : Nat) : Prop :=
  w b % m = w a % m ∧ (Orbit.x b^2-1) % m = (Orbit.x a^2-1) % m ∧
    U b % m = U a % m

private theorem difference {d : Nat} (hd : 65537 ≤ d) :
    w (d+1) = w d + (Orbit.x d^2 - 1) * (w d + Zhou.M d) := by
  have hv : 4 ≤ Orbit.x d ^ 2 := Nat.pow_le_pow_left (Orbit.v_ge _) 2
  rw [w_next hd,Orbit.step,Nat.mul_add,← Nat.add_assoc]
  have eq : Orbit.x d^2 * w d = w d + (Orbit.x d^2-1)*w d := by
    rw [Nat.add_comm (w d), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [eq]

theorem constant {B C : Nat} (hb : 65537 ≤ B) (hc : B ≤ C) :
    w B ≤ w C ∧ 2^(2*B-2) ∣ w C-w B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
  clear hc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,difference (by omega)]
    have h := U_factor (d:=B+k) (by omega)
    have hd : 2^(2*B-2) ∣ Orbit.x (B+k)^2-1 := by
      rw [h]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
    refine ⟨by omega,?_⟩
    rw [show ∀ x : Nat, w (B+k)+x-w B = (w (B+k)-w B)+x by intro x; omega]
    exact Nat.dvd_add ih.2 (Nat.dvd_trans hd (Nat.dvd_mul_right _ _))

private theorem combine {a b k : Nat} (hle : a ≤ b) (hd : 2^k ∣ b-a)
    (he : b % modulus = a % modulus) :
    b % (modulus * 2^k) = a % (modulus * 2^k) := by
  have ho : modulus.Coprime 2 := by decide
  have hh := (ho.pow_right k).mul_dvd_of_dvd_of_dvd
    (PrimeArithmetic.dvd_sub_of_mod_eq he.symm) hd
  rw [← Nat.sub_add_cancel hle, Nat.add_mod,Nat.mod_eq_zero_of_dvd hh,Nat.zero_add,Nat.mod_mod]

theorem residues {B C : Nat} (hb : 65537 ≤ B) (hc : B < C)
    (he : B % 360 = C % 360) :
    same B C (modulus * 2^(2*B-2)) := by
  obtain ⟨hm,hw⟩ := constant hb (Nat.le_of_lt hc)
  obtain ⟨_,hv,hu⟩ := dyadic (by omega) hc
  obtain ⟨aw,av,au⟩ := RestartPeriod.odd hb (by omega) he
  exact ⟨combine hm hw aw,combine hv.1 hv.2.1 av,combine hu.1 hu.2.1 au⟩

def divisor (d : Nat) := (w d).gcd (Orbit.x d^2-1)

theorem gcd_mod {d : Nat} (hd : 65537 ≤ d) :
    divisor d % 4 = 3^(seg 65537 (d-65537)) % 4 := by
  have h : divisor d =
      ProductCount.R ((List.range' 65537 (d-65537)).filter Zhou.hit) := by
    have hx := Orbit.interval 65537 (d-65537) (by decide)
    unfold Orbit.G at hx
    rw [Nat.add_sub_of_le hd] at hx
    exact hx
  rw [h,seg,List.countP_eq_length_filter]
  apply EndpointCollision.product_mod
  intro p hp
  have := List.mem_range'_1.mp (List.mem_filter.mp hp).1
  omega

theorem change {a b : Nat} (ha : 65537 ≤ a) (hb : a ≤ b) (h : seg a (b-a) = 1) :
    divisor a % 4 ≠ divisor b % 4 := by
  rw [gcd_mod ha,gcd_mod (by omega)]
  have hs := @Segments.join 65537 (a-65537) (b-a) (seg 65537 (a-65537)) 1 rfl
    (by rw [Nat.add_sub_of_le ha]; exact h)
  rw [show a-65537+(b-a) = b-65537 by omega] at hs
  rw [hs,Nat.pow_succ,Nat.mul_mod]
  have hm (n : Nat) : 3^n%4 = 1 ∨ 3^n%4 = 3 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  rcases hm (seg 65537 (a-65537)) with hh|hh <;> rw [hh] <;> decide

def Collision : Prop :=
  same 85936 86296 (modulus * 2^171870) ∧
  same 85936 (2^32) (modulus * 2^171870) ∧
  divisor 85936 % 4 ≠ divisor 86296 % 4

theorem collision (h : seg 85936 360 = 1) : Collision := by
  have h1 := residues (by decide : 65537 ≤ 85936) (by decide : 85936 < 86296) (by decide)
  have h2 := residues (by decide : 65537 ≤ 85936) (by decide : 85936 < 2^32) (by decide)
  rw [show 2*85936-2=171870 by decide] at h1 h2
  have h3 := @change 85936 86296 (by decide) (by decide) h
  exact ⟨h1,h2,h3⟩

#print axioms constant
#print axioms residues
#print axioms gcd_mod
#print axioms change
#print axioms collision
end Restart
