import EndpointPeriod

/-!
# Exact powers of two in differences of endpoint data

For any two endpoints B < C with B at least eight, the first
increment has strictly smaller valuation than every later increment.
All three coordinates refer to the integer recurrence starting at 3.
-/
namespace EndpointDyadic
open EndpointPeriod

/-- The difference b − a has exactly k factors of two. -/
def Exact (a b k : Nat) : Prop :=
  a ≤ b ∧ 2^k ∣ b-a ∧ ¬2^(k+1) ∣ b-a

theorem Exact.mod_eq {a b k j : Nat} (h : Exact a b k) (hj : j ≤ k) :
    b % 2^j = a % 2^j := by
  have hh := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hj) h.2.1)
  calc
    _ = (b-a+a) % 2^j := by rw [Nat.sub_add_cancel h.1]
    _ = _ := by rw [Nat.add_mod,hh,Nat.zero_add,Nat.mod_mod]

private theorem of_odd {a b k t : Nat} (hb : b = a+2^k*t) (ht : t%2 = 1) :
    Exact a b k := by
  refine ⟨by omega, ?_⟩
  rw [show b-a = 2^k*t by omega]
  refine ⟨Nat.dvd_mul_right _ _,?_⟩
  rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
  intro he
  have := Nat.mod_eq_zero_of_dvd he
  omega

private theorem afterwards {a b c j k : Nat} (h : Exact a b j)
    (h' : Exact b c k) (hlt : j < k) : Exact a c j := by
  have hab := h.1
  have hbc := h'.1
  have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 hlt) h'.2.1
  refine ⟨by omega,?_⟩
  rw [show c-a = (b-a)+(c-b) by omega]
  exact ⟨Nat.dvd_add h.2.1 (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd),
      fun he => h.2.2 ((Nat.dvd_add_iff_left hd).mpr he)⟩

private theorem onwards {a : Nat} {p : Nat → Prop}
    (start : p a) (step : ∀ d, a ≤ d → p d → p (d+1)) (d : Nat) (hd : a ≤ d) : p d := by
  induction d with
  | zero => rwa [show a = 0 by omega] at start
  | succ d ih =>
    by_cases e : a = d+1
    · rwa [e] at start
    · exact step d (by omega) (ih (by omega))

private theorem square_positive (d : Nat) : 1 ≤ Orbit.x d ^ 2 := by
  have : 4 ≤ Orbit.x d ^ 2 := Nat.pow_le_pow_left (Orbit.v_ge (d-2)) 2
  omega

theorem U_odd {d : Nat} (hd : 3 ≤ d) : U d % 2 = 1 := by
  refine onwards (p := fun i => U i % 2 = 1) (by decide) ?_ d hd
  intro i hi he
  rw [U_next hi,Nat.mul_mod,Nat.pow_mod,Orbit.odd hi,he]

theorem U_factor {d : Nat} (hd : 3 ≤ d) : Orbit.x d ^ 2 - 1 = 2^(2*d-2)*U d := by
  refine onwards (p := fun i => Orbit.x i ^ 2 - 1 = 2^(2*i-2)*U i)
    (by decide) ?_ d hd
  intro i hi he
  rw [Orbit.next hi,Orbit.factor (square_positive i),U_next hi,he,
    show 2*(i+1)-2=2*i-2+2 by omega,Nat.pow_add,show 2^2 = (4 : Nat) by decide]
  ac_rfl

theorem U_quotient {d : Nat} (hd : 3 ≤ d) :
    U d = (Orbit.x d ^ 2 - 1) / 2^(2*d-2) := by
  rw [U_factor hd,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

private theorem w_step {d : Nat} (hd : 3 ≤ d) :
    w (d+1) = w d + 2^(2*d-2)*U d*(w d + Zhou.M d) := by
  rw [w_next hd,Orbit.step,← U_factor hd,Nat.mul_add,← Nat.add_assoc]
  have he := congrArg (fun t : Nat => t * w d)
    (Nat.sub_add_cancel (square_positive d))
  dsimp only at he
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm] at he
  rw [he]

theorem w_seven {d : Nat} (hd : 4 ≤ d) :
    ∃ t : Nat, w d = 1+2^7*t ∧ t%2 = 1 := by
  refine onwards (p := fun i => ∃ t : Nat, w i = 1+2^7*t ∧ t%2 = 1)
    ⟨3,by decide,by decide⟩ ?_ d hd
  intro i hi he
  obtain ⟨t,ht,ho⟩ := he
  have hh : 4 ∣ w i + Zhou.M i := by
    have hm := Nat.mod_eq_zero_of_dvd
      (Nat.pow_dvd_pow 2 (show 2 ≤ i by omega))
    have hp := Nat.two_pow_pos i
    unfold Zhou.M
    omega
  obtain ⟨z,hz⟩ := hh
  have hd : 2^8 ∣ 2^(2*i-2)*U i*(w i+Zhou.M i) := by
    rw [hz,show 2^(2*i-2)*U i*(4*z)=2^(2*i-2+2)*(U i*z) by
      rw [Nat.pow_add,show 2^2 = (4 : Nat) by decide]; ac_rfl]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := hd
  exact ⟨t+2*r,by rw [w_step (by omega), hr,ht]; omega,by omega⟩

private theorem odd_product {a b : Nat} (ha : a%2=1) (hb : b%2=1) :
    (a*b)%2=1 := by rw [Nat.mul_mod,ha,hb]

theorem w_difference {d : Nat} (hd : 8 ≤ d) : Exact (w d) (w (d+1)) (2*d+5) := by
  obtain ⟨t,ht,ho⟩ := w_seven (d:=d) (by omega)
  obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 (show 8 ≤ d by omega)
  have hm : w d + Zhou.M d = 2^7 * (t+2*a) := by
    unfold Zhou.M
    have := Nat.two_pow_pos d
    omega
  apply of_odd (t:=U d * (t+2*a))
  · rw [w_step (by omega),hm,show 2*d+5 = 2*d-2+7 by omega,Nat.pow_add]
    ac_rfl
  · exact odd_product (U_odd (by omega)) (by omega)

theorem U_difference {d : Nat} (hd : 3 ≤ d) : Exact (U d) (U (d+1)) (2*d-2) := by
  apply of_odd (t:=U d * U d)
  · rw [U_next hd,← Nat.mul_assoc,← U_factor hd]
    have he := Nat.sub_add_cancel (square_positive d)
    conv => lhs; lhs; rw [← he]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  · exact odd_product (U_odd hd) (U_odd hd)

theorem square_difference {d : Nat} (hd : 3 ≤ d) :
    Exact (Orbit.x d ^ 2 - 1) (Orbit.x (d+1) ^ 2 - 1) (2*d-2) := by
  have hg := square_positive d
  apply of_odd (t:=U d * (4*Orbit.x d^2-1))
  · rw [Orbit.next hd,Orbit.factor hg,← Nat.mul_assoc (2^(2*d-2)),← U_factor hd]
    have he : 4*Orbit.x d^2-1+1 = 4*Orbit.x d^2 := by omega
    calc
      _ = (Orbit.x d ^ 2 - 1) * (4*Orbit.x d^2) := by ac_rfl
      _ = _ := by
        conv => lhs; rhs; rw [← he]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  · exact odd_product (U_odd hd) (by omega)

/-- All powers are exact. The first step fixes the valuation, as each
subsequent increment is divisible by a strictly higher power of two. -/
theorem dyadic {B C : Nat} (hB : 8 ≤ B) (hBC : B < C) :
    Exact (w B) (w C) (2*B+5) ∧
      Exact (Orbit.x B^2-1) (Orbit.x C^2-1) (2*B-2) ∧
      Exact (U B) (U C) (2*B-2) := by
  refine onwards (a:=B+1) (p:=fun d => Exact (w B) (w d) (2*B+5) ∧
      Exact (Orbit.x B^2-1) (Orbit.x d^2-1) (2*B-2) ∧ Exact (U B) (U d) (2*B-2))
    ⟨w_difference hB,square_difference (by omega),U_difference (by omega)⟩ ?_ C hBC
  rintro i hi ⟨hw,hv,hu⟩
  exact ⟨afterwards hw (w_difference (by omega)) (by omega),
         afterwards hv (square_difference (by omega)) (by omega),
         afterwards hu (U_difference (by omega)) (by omega)⟩

/-- At the preceding index the valuation of the first difference is
21, whereas the linear formula would give 19. -/
theorem at_seven : Exact (w 7) (w 8) 21 := by
  unfold Exact
  decide +kernel

#print axioms at_seven
#print axioms Exact.mod_eq
#print axioms U_odd
#print axioms U_factor
#print axioms U_quotient
#print axioms w_seven
#print axioms w_difference
#print axioms U_difference
#print axioms square_difference
#print axioms dyadic

end EndpointDyadic
