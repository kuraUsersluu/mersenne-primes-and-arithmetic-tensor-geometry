import EndpointPeriod

/-!
# A restart at the first exponent of the fifth interval

At 65537 only the second coordinate changes. The other three residues
come from the original recurrence at exponent 17. After 360 steps all
four residues return to this new initial row.
-/

namespace RestartPeriod
open EndpointPeriod (modulus U advance)

def w (d : Nat) := Orbit.W 65537 (d-65537)

theorem w_next {d : Nat} (hd : 65537 ≤ d) :
    w (d+1) = Orbit.step (Orbit.x d) (w d) (Zhou.M d) := by
  unfold w
  rw [show d+1-65537=d-65537+1 by omega, Orbit.W, show 65537+(d-65537)=d by omega]
  rfl

private def replace (r : Nat × Nat × Nat × Nat) (b : Nat) :=
  (r.1,b,r.2.2.1,r.2.2.2)

def state (d : Nat) := replace (EndpointPeriod.state d) (w d % modulus)

private theorem subtract {s : Nat} (hs : 1 ≤ s) :
    (s % modulus + (modulus-1)) % modulus = (s-1) % modulus := by
  have h : modulus-1 = (modulus-1)%modulus := by decide
  rw [h,← Nat.add_mod, show s+(modulus-1)=(s-1)+modulus by unfold modulus; omega,
    Nat.add_mod_right]

private def nextW (v b t : Nat) : Nat :=
  let s := (v*v) % modulus
  ((s*b) % modulus + (((s+(modulus-1)) % modulus)*t) % modulus) % modulus

private theorem reduce (v b t : Nat) (hv : 2 ≤ v) :
    nextW (v % modulus) (b % modulus) (t % modulus) =
      Orbit.step v b t % modulus := by
  have hs : 1 ≤ v*v := Nat.mul_pos (by omega) (by omega)
  unfold nextW
  dsimp only
  rw [← Nat.mul_mod v v,subtract hs,← Nat.mul_mod,← Nat.mul_mod,← Nat.add_mod,
    Orbit.step,Nat.pow_two]

theorem state_next {d : Nat} (hd : 65537 ≤ d) : state (d+1) = advance (state d) := by
  rw [state, EndpointPeriod.state_next (by omega), w_next hd,
    ← reduce (Orbit.x d) _ _ (Orbit.v_ge _)]
  rfl

private theorem original (k : Nat) :
    EndpointPeriod.state (17+360*k) = EndpointPeriod.state 17 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,EndpointPeriod.period (by omega),ih]

theorem initial : state 65537 = (941909767,1,131071,3471133953) := by
  have h : EndpointPeriod.state 65537 = EndpointPeriod.state (16+1) := original 182
  rw [state,h,EndpointPeriod.state_next (by decide),EndpointPeriod.table.2.1]
  rfl

private def rows : Nat → Nat × Nat × Nat × Nat
  | 0 => (941909767,1,131071,3471133953)
  | n+1 => advance (rows n)

private theorem rows_eq (n : Nat) : rows n = state (65537+n) := by
  induction n with
  | zero => exact initial.symm
  | succ n ih =>
    rw [rows,ih,← Nat.add_assoc,state_next (by omega)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem computed :
    rows 239 = (3431174272,11402781244,9732938685,1229261817) ∧
    rows 360 = rows 0 := by
  decide +kernel

theorem table :
    state (65537+239) = (3431174272,11402781244,9732938685,1229261817) ∧
    state (65537+360) = state 65537 := by
  have h := computed
  rw [rows_eq,rows_eq,rows_eq] at h
  exact h

theorem period {d : Nat} (hd : 65537 ≤ d) : state (d+360) = state d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction n with
  | zero => exact table.2
  | succ n ih =>
    rw [show 65537+(n+1)+360=(65537+n+360)+1 by omega,
      show 65537+(n+1)=(65537+n)+1 by omega,
      state_next (by omega),state_next (d:=65537+n) (by omega),ih]

theorem same {B C : Nat} (hb : 65537 ≤ B) (hc : 65537 ≤ C)
    (he : B % 360 = C % 360) : state C = state B := by
  have rep (d : Nat) (hd : 65537 ≤ d) (k : Nat) : state (d+360*k) = state d := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,period (by omega),ih]
  have eq : C+360*(B/360) = B+360*(C/360) := by omega
  rw [← rep C hc (B/360),eq,rep B hb]

private theorem square (d : Nat) :
    (Orbit.x d ^ 2 - 1) % modulus =
      ((state d).1 ^ 2 % modulus + (modulus-1)) % modulus := by
  have h : 2 ≤ Orbit.x d := Orbit.v_ge _
  have hs : 1 ≤ Orbit.x d ^ 2 := by
    have := Nat.pow_le_pow_left h 2
    omega
  rw [← subtract hs, Nat.pow_mod]
  rfl

theorem odd {B C : Nat} (hb : 65537 ≤ B) (hc : 65537 ≤ C)
    (he : B % 360 = C % 360) :
    w C % modulus = w B % modulus ∧
    (Orbit.x C ^ 2 - 1) % modulus = (Orbit.x B ^ 2 - 1) % modulus ∧
    U C % modulus = U B % modulus := by
  have hs := same hb hc he
  refine ⟨congrArg (fun r => r.2.1) hs, ?_, congrArg (fun r => r.2.2.2) hs⟩
  rw [square,square,hs]

/-- The two short endpoints and the upper endpoint all have residue
256 modulo 360. The order of these three entries is w, x²−1, U. -/
theorem values {d : Nat} (hd : 65537 ≤ d) (he : d % 360 = 256) :
    w d % modulus = 11402781244 ∧
    (Orbit.x d ^ 2 - 1) % modulus = 470954883 ∧ U d % modulus = 1229261817 := by
  have hs := same (B:=65537+239) (by decide) hd (by rw [he])
  rw [square]
  change (state d).2.1 = _ ∧ _ ∧ (state d).2.2.2 = _
  rw [hs,table.1]
  decide

#print axioms w_next
#print axioms state_next
#print axioms initial
#print axioms table
#print axioms period
#print axioms same
#print axioms odd
#print axioms values
end RestartPeriod
