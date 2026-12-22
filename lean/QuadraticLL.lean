import PrimeArithmetic
import MersenneGauss

/-! Lucas–Lehmer prime divisors, using only natural-number pairs for a+b√3. -/

namespace QuadraticLL
open PrimeArithmetic

def s : Nat → Nat
  | 0 => 4
  | j+1 => (s j)^2 - 2

private abbrev D := Nat × Nat
private def mul (u v : D) : D :=
  (u.1*v.1 + 3*u.2*v.2, u.1*v.2 + u.2*v.1)
private def add (u v : D) : D := (u.1+v.1,u.2+v.2)
private def sc (a : Nat) (u : D) : D := (a*u.1, a*u.2)

private def pw (u : D) : Nat → D
  | 0 => (1,0)
  | k+1 => mul (pw u k) u

private theorem assoc (u v w : D) : mul (mul u v) w = mul u (mul v w) := by
  apply Prod.ext <;> simp only [mul] <;> grind
private theorem comm (u v : D) : mul u v = mul v u := by
  apply Prod.ext <;> simp only [mul] <;> grind
private theorem oneMul (u : D) : mul (1,0) u = u := by simp [mul]
private theorem mulOne (u : D) : mul u (1,0) = u := by simp [mul]
private theorem pwAdd (u : D) (a b : Nat) :
    pw u (a+b) = mul (pw u a) (pw u b) := by
  induction b with
  | zero => simp [pw, mulOne]
  | succ b ih => rw [← Nat.add_assoc, pw, ih, pw, assoc]

private theorem pwMul (u : D) (a b : Nat) :
    pw u (a*b) = pw (pw u a) b := by
  induction b with
  | zero => simp [pw]
  | succ b ih => rw [Nat.mul_succ, pwAdd, ih, pw]

private theorem scalePow (a : Nat) (u : D) (n : Nat) :
    pw (sc a u) n = sc (a^n) (pw u n) := by
  induction n with
  | zero => simp [pw, sc]
  | succ n ih =>
    rw [pw, ih, pw, Nat.pow_succ]
    apply Prod.ext <;> simp only [mul,sc] <;> grind

private theorem cpSmall {q n : Nat} (hq : Prime q) (hn : 0 < n) (hb : n < q) :
    q.Coprime n := coprime_of_prime hq (fun h => Nat.not_le_of_gt hb (Nat.le_of_dvd hn h))

/-! Weighted Pascal rows for (u+v)^n. -/

private def row (u v : D) : Nat → Nat → D
  | 0, 0 => (1,0)
  | 0, _+1 => (0,0)
  | n+1, 0 => mul u (row u v n 0)
  | n+1, k+1 => add (mul u (row u v n (k+1))) (mul v (row u v n k))

private theorem rowOut (u v : D) {n k : Nat} (h : n < k) :
    row u v n k = (0,0) := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [row, ih (show n < k+1 by omega), ih (show n < k by omega)]
      simp [add,mul]

private theorem rowFirst (u v : D) (n : Nat) : row u v n 0 = pw u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, ih, comm, pw]

private theorem rowLast (u v : D) (n : Nat) : row u v n n = pw v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row, rowOut u v (show n < n+1 by omega), ih, comm v, pw]
    simp [add,mul]

private theorem rowWeight (u v : D) (n k : Nat) :
    sc (k+1) (row u v (n+1) (k+1)) = sc (n+1) (mul v (row u v n k)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [row,add,sc,mul]
    | succ k => rw [rowOut u v (by omega), rowOut u v (by omega)]; simp [sc,mul]
  | succ n ih =>
    rw [row]
    have h1 := ih k
    cases k with
    | zero =>
      rw [row.eq_3]
      have hh : sc (0+1) (row u v (n+1) (0+1)) = row u v (n+1) (0+1) := by simp [sc]
      rw [hh] at h1
      rw [h1]
      apply Prod.ext <;> simp only [sc,mul,add] <;> grind
    | succ k =>
      have h2 := ih k
      have ident (a b : D) :
          sc (k+1+1) (add (mul u a) (mul v b)) =
          add (mul u (sc (k+1+1) a)) (add (mul v (sc (k+1) b)) (mul v b)) := by
        apply Prod.ext <;> simp only [sc,mul,add] <;> grind
      rw [ident, h1, h2, row.eq_4 u v n k]
      apply Prod.ext <;> simp only [sc,mul,add] <;> grind

private def tot (u v : D) (n : Nat) : Nat → D
  | 0 => row u v n 0
  | k+1 => add (tot u v n k) (row u v n (k+1))

private theorem totStep (u v : D) (n k : Nat) :
    tot u v (n+1) (k+1) = add (mul u (tot u v n (k+1))) (mul v (tot u v n k)) := by
  induction k with
  | zero =>
    rw [tot, tot, tot, tot, tot, row.eq_3, row.eq_4]
    apply Prod.ext <;> simp only [add,mul] <;> grind
  | succ k ih =>
    rw [tot, ih, row.eq_4 u v n (k+1), tot.eq_2 u v n (k+1)]
    conv => rhs; arg 2; arg 2; rw [tot]
    apply Prod.ext <;> simp only [add,mul] <;> grind

private theorem totAll (u v : D) (n : Nat) : tot u v n n = pw (add u v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [totStep, tot, rowOut u v (by omega), ih, pw]
    apply Prod.ext <;> simp only [add,mul] <;> grind

private def red (q : Nat) (u : D) : D := (u.1%q,u.2%q)
private theorem redMul (q : Nat) (u v : D) :
    red q (mul u v) = red q (mul (red q u) (red q v)) := by
  have h (a b c : Nat) : c*(a%q)*(b%q)%q = c*a*b%q := by
    rw [Nat.mul_right_comm c (a%q), Nat.mul_mod_mod, Nat.mul_right_comm, Nat.mul_mod_mod]
  apply Prod.ext <;> simp only [mul,red] <;> (conv => lhs; rw [Nat.add_mod]) <;> (conv => rhs; rw [Nat.add_mod]) <;>
    simp only [h, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem redAdd (q : Nat) (u v : D) :
    red q (add u v) = red q (add (red q u) (red q v)) := by
  simp only [add,red,Nat.add_mod_mod,Nat.mod_add_mod]

private theorem innerRow {q : Nat} (hq : Prime q) (u v : D) {k : Nat}
    (hk : 0 < k) (hl : k < q) : red q (row u v q k) = (0,0) := by
  cases q with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have h := rowWeight u v n k
      have hc := cpSmall hq hk hl
      have hh : ∀ a b : Nat, (k+1)*a = (n+1)*b → a%(n+1)=0 := by
        intro a b e
        exact Nat.mod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_left ⟨b,e⟩)
      exact Prod.ext (hh _ _ (congrArg Prod.fst h)) (hh _ _ (congrArg Prod.snd h))

private theorem frobAdd {q : Nat} (hq : Prime q) (u v : D) :
    red q (pw (add u v) q) = red q (add (pw u q) (pw v q)) := by
  have hm (k : Nat) (h : k < q) : red q (tot u v q k) = red q (pw u q) := by
    induction k with
    | zero => rw [tot,rowFirst]
    | succ k ih =>
      rw [tot, redAdd, innerRow hq u v (by omega) h, ih (by omega)]
      simp [add,red]
  have h0 := hq.1
  rw [← totAll, show tot u v q q = add (tot u v q (q-1)) (row u v q q) by
      cases q with
      | zero => omega
      | succ q => rfl, rowLast, redAdd, hm _ (by omega), ← redAdd]

/-! Frobenius on a+√3. -/
private theorem odd {q : Nat} (hq : Prime q) (h : 3 < q) :
    (q-1)/2 * 2 + 1 = q := by
  by_cases hd : 2 ∣ q
  · rcases hq.2 2 hd with he | he <;> omega
  · omega

private theorem pwReal (a n : Nat) : pw (a,0) n = (a^n,0) := by
  induction n with
  | zero => simp [pw]
  | succ n ih => simp [pw,ih,Nat.pow_succ,mul]

private theorem frob {q a : Nat} (hq : Prime q) (h : 3 < q)
    (ha : 0 < a) (hl : a < q) :
    red q (pw (a,1) q) = (a,3^((q-1)/2)%q) := by
  have hr : pw (0,1) q = (0,3^((q-1)/2)) := by
    have e := odd hq h
    conv => lhs; arg 2; rw [← e, Nat.mul_comm]
    rw [pw, pwMul, show pw (0,1) 2 = (3,0) by rfl, pwReal]
    simp [mul]
  have hf := fermat hq (show ¬q ∣ a from fun hd => Nat.not_le_of_gt hl (Nat.le_of_dvd ha hd))
  have hpow : a^q % q = a := by
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ q by omega)]
    rw [Nat.pow_succ, Nat.mul_mod, hf, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hl]
  rw [show (a,1) = add (a,0) (0,1) by simp [add], frobAdd hq, hr, pwReal]
  simp [add, red, hpow]

private theorem redOne {q : Nat} (h : 1 < q) : red q (1,0) = (1,0) := by
  simp [red,Nat.mod_eq_of_lt h]

private theorem pwOfOne {u : D} {q m : Nat} (hq : 1 < q)
    (h : red q (pw u m) = (1,0)) (k : Nat) : red q (pw u (m*k)) = (1,0) := by
  induction k with
  | zero => simp [pw,redOne hq]
  | succ k ih => rw [Nat.mul_succ, pwAdd, redMul, ih, h, oneMul, redOne hq]

private theorem pwGcd {u : D} {q m n : Nat} (hq : 1 < q)
    (hm : red q (pw u m) = (1,0)) (hn : red q (pw u n) = (1,0)) :
    red q (pw u (Nat.gcd m n)) = (1,0) := by
  induction m,n using Nat.gcd.induct with
  | case1 n => rwa [Nat.gcd_zero_left]
  | case2 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    have hh : red q (pw u (n%m + m*(n/m))) = (1,0) := by rwa [Nat.mod_add_div]
    rw [pwAdd, redMul, pwOfOne hq hm, mulOne] at hh
    simpa only [red,Nat.mod_mod] using hh

private theorem posDiv {q : Nat} (hq : Prime q) (h : 3 < q) :
    3^((q-1)/2)%q = 1 ∨ 3^((q-1)/2)%q = q-1 := by
  let a := 3^((q-1)/2)
  have hf := fermat hq (show ¬q ∣ 3 from fun hd =>
    Nat.not_le_of_gt h (Nat.le_of_dvd (by decide) hd))
  have he : a^2%q = 1 := by
    unfold a
    rw [← Nat.pow_mul, show (q-1)/2*2 = q-1 by have := odd hq h; omega]
    exact hf
  have hp : 0 < a := Nat.pow_pos (by decide)
  have hu : q ∣ (a-1)*(a+1) := by
    rw [show (a-1)*(a+1) = a^2-1 by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one,Nat.one_mul,Nat.pow_two]; omega]
    have e := Nat.mod_add_div (a^2) q
    rw [he] at e
    exact ⟨a^2/q, by omega⟩
  by_cases hd : q ∣ a-1
  · left
    obtain ⟨b,hb⟩ := hd
    change a%q = 1
    rw [show a = 1+q*b by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.1]
  · right
    obtain ⟨b,hb⟩ := (coprime_of_prime hq hd).dvd_of_dvd_mul_left hu
    cases b with
    | zero => simp at hb
    | succ b =>
      rw [Nat.mul_succ] at hb
      change a%q = q-1
      rw [show a = (q-1)+q*b by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private abbrev α : D := (2,1)

/-- The mod-q inverse of 2+√3 is represented by (2,q-1). -/
private theorem inverse {q : Nat} (h : 3 < q) :
    red q (mul α (2,q-1)) = (1,0) := by
  simp only [red,mul]
  rw [show 2*2+3*1*(q-1) = 1+3*q by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (show 1 < q by omega),
    show 2*(q-1)+1*2 = 2*q by omega, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)]

private theorem reduceAlpha {q : Nat} (h : 3 < q) :
    red q α = α := by
  simp only [red,α,Nat.mod_eq_of_lt (show 2 < q by omega),
    Nat.mod_eq_of_lt (show 1 < q by omega)]

private theorem rmLeft (q : Nat) (u v : D) :
    red q (mul u v) = red q (mul (red q u) v) := by
  rw [redMul q u v, redMul q (red q u) v]
  simp only [red, Nat.mod_mod]

private theorem periods {q : Nat} (hq : Prime q) (h : 3 < q) :
    red q (pw α (q-1)) = (1,0) ∨ red q (pw α (q+1)) = (1,0) := by
  have hf : red q (pw α q) = (2,3^((q-1)/2)%q) := frob hq h (by decide) (by omega)
  rcases posDiv hq h with ha | ha
  · left
    rw [ha] at hf
    have hu : mul (pw α (q-1)) α = pw α q := by
      rw [← pw.eq_2, show (q-1).succ = q by omega]
    have hv := congrArg (fun u => red q (mul u (2,q-1))) hf
    dsimp only at hv
    rw [← rmLeft, ← hu, assoc, redMul, inverse h, mulOne] at hv
    simp only [red, Nat.mod_mod] at hv
    exact hv
  · right
    rw [ha] at hf
    rw [pw, redMul, hf, reduceAlpha h, comm, inverse h]

private theorem norm (n : Nat) :
    (pw α n).1 ^ 2 = 1 + 3 * (pw α n).2 ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have id (a b : Nat) :
        (a*2+3*b*1)^2+3*b^2 = a^2+3*(a*1+b*2)^2 := by grind
    have he := id (pw α n).1 (pw α n).2
    rw [ih] at he
    rw [pw]
    simp only [mul,α] at *
    omega

private theorem realDouble (n : Nat) :
    (pw α (n*2)).1 + 1 = 2 * (pw α n).1^2 := by
  rw [Nat.mul_two, pwAdd]
  have hh := norm n
  simp only [mul, Nat.pow_two, Nat.mul_assoc] at *
  omega

private theorem trace (j : Nat) : s j = 2 * (pw α (2^j)).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [s, ih, Nat.pow_succ 2 j, Nat.mul_pow]
    have h := realDouble (2^j)
    omega

private theorem negOfZero {q j : Nat} (hq : Prime q) (h : 3 < q) (hd : q ∣ s j) :
    red q (pw α (2^(j+1))) = (q-1,0) := by
  rw [trace] at hd
  have hu := (cpSmall hq (by decide : 0 < 2) (by omega)).dvd_of_dvd_mul_left hd
  have hx := realDouble (2^j)
  have hf : q ∣ (pw α (2^j*2)).1 + 1 := by
    rw [hx, Nat.pow_two]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hu _) _
  have hs : q ∣ (pw α (2^j*2)).2 := by
    rw [Nat.mul_two,pwAdd]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hu _) (Nat.dvd_mul_left_of_dvd hu _)
  rw [Nat.pow_succ 2 j, red, Nat.mod_eq_zero_of_dvd hs]
  obtain ⟨k,hk⟩ := hf
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [Nat.mul_succ q k] at hk
    rw [show (pw α (2^j*2)).1 = q-1 + q*k by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show q-1 < q by omega)]

private theorem properTwo {d j : Nat} (h : d ∣ 2^(j+1)) :
    d = 2^(j+1) ∨ d ∣ 2^j := by
  rw [Nat.pow_succ 2 j] at h ⊢
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp h
  have hb' := Nat.le_of_dvd (by decide) hb
  have hb0 : b ≠ 0 := by intro h0; subst b; simp at hb
  rw [← he]
  rcases (show b=1 ∨ b=2 by omega) with rfl | rfl
  · right
    rwa [Nat.mul_one]
  · cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.dvd_one] at ha
      left
      rw [ha, Nat.pow_zero]
    | succ j =>
      rcases properTwo ha with ha' | ha'
      · left
        rw [ha']
      · right
        rw [Nat.pow_succ]
        exact Nat.mul_dvd_mul_right ha' 2
termination_by j

private theorem maxOrder {q j n : Nat} (hq : Prime q) (h : 3 < q) (hd : q ∣ s j)
    (hn : red q (pw α n) = (1,0)) : 2^(j+2) ∣ n := by
  have hu := negOfZero hq h hd
  have hv : red q (pw α (2^(j+2))) = (1,0) := by
    rw [Nat.pow_succ 2 (j+1), Nat.mul_two, pwAdd, redMul, hu]
    have ht : (q-1)*(q-1) = 1+(q-2)*q := by
      have hf : (q-1)*(q-1)+2*q = q*q+1 := by
        have hm : q = (q-1)+1 := by omega
        conv => lhs; arg 2; arg 2; rw [hm]
        conv => rhs; rw [hm]
        grind
      rw [Nat.sub_mul q 2 q]
      have := Nat.mul_le_mul_right q (show 2 ≤ q by omega)
      omega
    simp [red,mul,ht,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hq.1]
  have hc := pwGcd hq.1 hv hn
  rcases properTwo (Nat.gcd_dvd_left (2^(j+2)) n) with he | he
  · rw [← he]
    exact Nat.gcd_dvd_right _ _
  · obtain ⟨k,hk⟩ := he
    rw [hk, pwOfOne hq.1 hc] at hu
    have hq1 := congrArg Prod.fst hu
    dsimp at hq1
    omega

/-- Every odd prime divisor greater than 3 of the j-th Lucas–Lehmer
term is ±1 modulo 2^(j+2). -/
theorem primeDivisor {q j : Nat} (hq : Prime q) (hq3 : 3 < q) (hd : q ∣ s j) :
    2^(j+2) ∣ q-1 ∨ 2^(j+2) ∣ q+1 :=
  (periods hq hq3).imp (maxOrder hq hq3 hd) (maxOrder hq hq3 hd)

#print axioms primeDivisor

/-! The reverse implication via (1+√3)² = 2(2+√3). -/
private theorem betaValue {q : Nat} (hq : Prime q) (h : 3 < q)
    (h3 : 3^((q-1)/2) % q = q-1) :
    (pw (1,1) (q+1)).1 % q = q-2 := by
  have hf : red q (pw (1,1) q) = (1,q-1) := by
    rw [frob hq h (by decide : 0 < 1) (by omega), h3]
  have hr : red q (pw (1,1) (q+1)) = red q (mul (1,q-1) (1,1)) := by
    rw [pw, rmLeft, hf]
  have hs := congrArg Prod.fst hr
  simp only [red, mul] at hs
  rw [hs, show 1*1+3*(q-1)*1 = q-2+2*q by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem primeTrace {q j : Nat} (hq : Prime q) (h : 3 < q)
    (h2 : 2^((q-1)/2) % q = 1) (h3 : 3^((q-1)/2) % q = q-1)
    (he : (q-1)/2+1 = 2^j*2) : q ∣ s j := by
  have hb := betaValue hq h h3
  have hf : q+1 = 2 * (2^j*2) := by have := odd hq h; omega
  rw [hf, pwMul, show pw (1,1) 2 = sc 2 α by rfl, scalePow] at hb
  change 2^(2^j*2) * (pw α (2^j*2)).1 % q = q-2 at hb
  have hpow : 2^(2^j*2) % q = 2 := by
    rw [← he, Nat.pow_succ, Nat.mul_mod, h2, Nat.one_mul, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mul_mod, hpow, Nat.mul_mod_mod] at hb
  have hd : q ∣ 2 * ((pw α (2^j*2)).1 + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mod, hb, Nat.mod_eq_of_lt (show 2 < q by omega),
      Nat.sub_add_cancel (show 2 ≤ q by omega), Nat.mod_self]
  have hc := cpSmall hq (by decide : 0 < 2) (by omega)
  have hu := hc.dvd_of_dvd_mul_left hd
  rw [realDouble] at hu
  have hs := hc.dvd_of_dvd_mul_left hu
  rw [Nat.pow_two] at hs
  rw [trace]
  by_cases hv : q ∣ (pw α (2^j)).1
  · exact Nat.dvd_mul_left_of_dvd hv _
  · exact (hv ((coprime_of_prime hq hv).dvd_of_dvd_mul_left hs)).elim

/-- A prime Mersenne number divides the corresponding Lucas–Lehmer term. -/
theorem primeMersenne {p : Nat} (hp : 2 < p) (h : Prime (2^p-1)) :
    2^p-1 ∣ s (p-2) := by
  by_cases hp3 : p=3
  · subst p
    decide
  have hp4 : 4 ≤ p := by omega
  have hb := Nat.pow_le_pow_right (show 0 < 2 by decide) hp4
  have hh : 3 < 2^p-1 := by omega
  apply primeTrace h hh (mersenneTwo hp4 rfl h) (mersenneThree hp4 rfl h)
  have hpow : 2^p = (2^(p-2)*2)*2 := by
    rw [← Nat.pow_succ, ← Nat.pow_succ, show (p-2).succ.succ = p by omega]
  omega

#print axioms primeMersenne
end QuadraticLL
