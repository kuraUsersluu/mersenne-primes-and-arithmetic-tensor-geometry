import Orbit

/-!
# A repeated row in the interval recurrence

The state at exponent d consists of the residues of v_d, w_d, M_d and U_d.
The fourth coordinate is the odd part of v_d^2 − 1. Every update is
verified against the exact recurrence before the four rows are checked.
-/
namespace EndpointPeriod

def modulus : Nat := 14599309725

def w (d : Nat) := Orbit.W 3 (d-3)

theorem w_three : w 3 = 1 := rfl

theorem w_next {d : Nat} (hd : 3 ≤ d) :
    w (d+1) = Orbit.step (Orbit.x d) (w d) (Zhou.M d) := by
  unfold w
  rw [show d+1-3=d-3+1 by omega, Orbit.W, show 3+(d-3)=d by omega]
  rfl

private def auxU : Nat → Nat
  | 0 => 3
  | n+1 => Orbit.x (3+n) ^ 2 * auxU n

def U (d : Nat) := auxU (d-3)

theorem U_three : U 3 = 3 := rfl

theorem U_next {d : Nat} (hd : 3 ≤ d) :
    U (d+1) = Orbit.x d ^ 2 * U d := by
  unfold U
  rw [show d+1-3=d-3+1 by omega, auxU, show 3+(d-3)=d by omega]


def state (d : Nat) : Nat × Nat × Nat × Nat :=
  (Orbit.x d % modulus, w d % modulus, Zhou.M d % modulus, U d % modulus)

private def add (a b : Nat) := (a+b) % modulus
private def mul (a b : Nat) := (a*b) % modulus
private def subOne (a : Nat) := add a (modulus-1)

private theorem add_reduce (a b : Nat) :
    add (a%modulus) (b%modulus) = (a+b)%modulus :=
  (Nat.add_mod a b modulus).symm

private theorem mul_reduce (a b : Nat) :
    mul (a%modulus) (b%modulus) = (a*b)%modulus :=
  (Nat.mul_mod a b modulus).symm

private theorem subOne_reduce {a : Nat} (ha : 1 ≤ a) :
    subOne (a%modulus) = (a-1)%modulus := by
  unfold subOne
  have h : modulus-1 = (modulus-1)%modulus := by decide
  rw [h,add_reduce,show a+(modulus-1)=(a-1)+modulus by unfold modulus; omega,
    Nat.add_mod_right]

def advance (row : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (v,b,t,u) := row
  let s := mul v v
  (subOne (mul 2 s), add (mul s b) (mul (subOne s) t), add (mul 2 t) 1, mul s u)

theorem state_next {d : Nat} (hd : 3 ≤ d) : state (d+1) = advance (state d) := by
  have ht : Zhou.M (d+1) = 2*Zhou.M d+1 := by
    have hh := Nat.two_pow_pos d
    unfold Zhou.M
    rw [Nat.pow_succ]
    omega
  have hv : 2 ≤ Orbit.x d := Orbit.v_ge _
  have hs : 1 ≤ Orbit.x d * Orbit.x d :=
    Nat.mul_pos (by omega) (by omega)
  have h2 : 1 ≤ 2*(Orbit.x d * Orbit.x d) := by omega
  rw [state,Orbit.next hd,w_next hd,Orbit.step,ht,U_next hd,Nat.pow_two]
  unfold advance state
  dsimp only
  rw [mul_reduce, show 2 = 2%modulus by decide, show 1 = 1%modulus by decide]
  simp only [mul_reduce, subOne_reduce hs, subOne_reduce h2,add_reduce]
  rfl

private def rows : Nat → Nat × Nat × Nat × Nat
  | 0 => (7,1,7,3)
  | n+1 => advance (rows n)

private theorem rows_eq (n : Nat) : rows n = state (3+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows,ih,← Nat.add_assoc,state_next (by omega)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem computed :
    rows 4 = (1573080307,7988254561,127,213129588) ∧
    rows 13 = (3431174272,1174139260,65535,1229261817) ∧
    rows 253 = (3431174272,1174139260,9732938685,1229261817) ∧
    rows 364 = (1573080307,7988254561,127,213129588) := by
  decide +kernel

theorem table :
    state 7 = (1573080307,7988254561,127,213129588) ∧
    state 16 = (3431174272,1174139260,65535,1229261817) ∧
    state 256 = (3431174272,1174139260,9732938685,1229261817) ∧
    state 367 = (1573080307,7988254561,127,213129588) := by
  have h := computed
  rw [rows_eq,rows_eq,rows_eq,rows_eq] at h
  exact h

/-- From row seven on, translating by 360 preserves every entry. -/
theorem period {d : Nat} (hd : 7 ≤ d) : state (d+360) = state d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction n with
  | zero => exact table.2.2.2.trans table.1.symm
  | succ n ih =>
    rw [show 7+(n+1)+360=(7+n+360)+1 by omega,
        show 7+(n+1)=(7+n)+1 by omega,
        state_next (by omega),state_next (d:=7+n) (by omega),ih]

private theorem reduce_state {d k : Nat} (hk : 7 ≤ k) (hr : d%360=k) :
    state d = state k := by
  have h := Nat.mod_add_div d 360
  rw [hr] at h
  suffices hs : ∀ n, state (k+360*n) = state k by
    rw [← h,hs]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,period (by omega),ih]

theorem Y_square (j : Nat) : Zhou.Y (j+1) = Zhou.Y j ^ 2 := by
  unfold Zhou.Y
  rw [Nat.pow_succ 2 j, Nat.pow_mul]

theorem endpoints {j : Nat} (hj : 3 ≤ j) :
    Zhou.Y j % 360 = 256 ∨ Zhou.Y j % 360 = 16 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [← Nat.add_assoc,Y_square,Nat.pow_mod]
    rcases ih with h|h <;> rw [h] <;> decide

/-- The Mersenne entry may change. The other three entries agree. -/
private theorem matching {j : Nat} (hj : 3 ≤ j) :
    Orbit.x (Zhou.Y j) % modulus = 3431174272 ∧
    w (Zhou.Y j) % modulus = 1174139260 ∧ U (Zhou.Y j) % modulus = 1229261817 := by
  change (state (Zhou.Y j)).1 = _ ∧ (state (Zhou.Y j)).2.1 = _ ∧
    (state (Zhou.Y j)).2.2.2 = _
  rcases endpoints hj with h|h
  · rw [reduce_state (by decide) h,table.2.2.1]
    exact ⟨rfl,rfl,rfl⟩
  · rw [reduce_state (by decide) h,table.2.1]
    exact ⟨rfl,rfl,rfl⟩

private theorem square_sub (d : Nat) :
    (Orbit.x d ^ 2 - 1) % modulus =
      subOne (mul (Orbit.x d % modulus) (Orbit.x d % modulus)) := by
  have hv : 2 ≤ Orbit.x d := Orbit.v_ge _
  have hs : 1 ≤ Orbit.x d * Orbit.x d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.pow_two,mul_reduce,subOne_reduce hs]

/-- The odd modulus in the endpoint collision for every Zhou interval
starting at B = Y_j with j ≥ 3. -/
theorem odd_period {j : Nat} (hj : 3 ≤ j) :
    w (Zhou.Y j ^ 2) % modulus = w (Zhou.Y j) % modulus ∧
    (Orbit.x (Zhou.Y j ^ 2) ^ 2 - 1) % modulus = (Orbit.x (Zhou.Y j) ^ 2 - 1) % modulus ∧
    U (Zhou.Y j ^ 2) % modulus = U (Zhou.Y j) % modulus := by
  rw [← Y_square]
  obtain ⟨h₁,h₂,h₃⟩ := matching hj
  obtain ⟨g₁,g₂,g₃⟩ := matching (show 3 ≤ j+1 by omega)
  refine ⟨g₂.trans h₂.symm,?_,g₃.trans h₃.symm⟩
  rw [square_sub,square_sub,g₁,h₁]

#print axioms w_next
#print axioms U_next
#print axioms state_next
#print axioms table
#print axioms period
#print axioms endpoints
#print axioms odd_period

end EndpointPeriod
