import PowerMoments

/-! Precision in each power sum. The argument applies to the actual
factorization used for recovery. A shift in position j is divisible by 2^j.
Every contribution from the i-th moment therefore has a factor 2^T_{m-i}. -/

namespace PowerMoments

def precision (m i : Nat) := triangle m - triangle (m-i)

private def multiples : Nat → List Nat → Prop
  | _, [] => True
  | a, c :: cs => 2^(a+1) ∣ c ∧ multiples (a+1) cs

private theorem multiples_double (a : Nat) (cs : List Nat) (h : multiples a cs) :
    multiples (a+1) (cs.map (2*·)) := by
  induction cs generalizing a with
  | nil => trivial
  | cons c cs ih =>
    rw [multiples] at h
    rw [List.map_cons, multiples, Nat.pow_succ']
    exact ⟨Nat.mul_dvd_mul_left _ h.1, ih _ h.2⟩

private theorem multiples_shifts (m : Nat) : multiples 0 (shifts m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [shifts, multiples]
    exact ⟨Nat.dvd_mul_right _ _, multiples_double 0 _ ih⟩

private theorem amplify {x y t a b : Nat} (h : x*a % t = y*a % t)
    (hd : a ∣ b) : x*b % t = y*b % t := by
  obtain ⟨z,hz⟩ := hd
  rw [hz, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_mod, h, ← Nat.mul_mod]

/-- Starting with position a+1, the first r shifts contribute at least
(a+1) + ... + (a+r) = T_r + a*r factors of two. -/
private theorem combine_weighted (cs : List Nat) (a : Nat)
    (hs : multiples a cs) {C D : Nat → Nat} (k w t : Nat)
    (h : ∀ i, i ≤ cs.length →
      C (k+i) * (w * 2^(triangle (cs.length-i) + a*(cs.length-i))) % t =
      D (k+i) * (w * 2^(triangle (cs.length-i) + a*(cs.length-i))) % t) :
    combine cs C k * w % t = combine cs D k * w % t := by
  induction cs generalizing k w a with
  | nil => simpa [combine, triangle] using h 0 (by simp)
  | cons c cs ih =>
    rw [multiples] at hs
    simp only [List.length_cons] at h
    have left := ih (a+1) hs.2 (k+1) w (by
      intro i hi
      have hh := h (i+1) (by omega)
      rw [Nat.succ_sub_succ_eq_sub, show k+(i+1) = k+1+i by omega] at hh
      apply amplify hh
      apply Nat.mul_dvd_mul_left
      apply Nat.pow_dvd_pow
      rw [Nat.add_mul]
      omega)
    have right := ih (a+1) hs.2 k (w*c) (by
      intro i hi
      have hh := h i (by omega)
      rw [show cs.length+1-i = cs.length-i+1 by omega, triangle,
        Nat.mul_add, Nat.mul_one] at hh
      apply amplify hh
      rw [Nat.mul_assoc]
      apply Nat.mul_dvd_mul_left
      have he : cs.length-i+1 + triangle (cs.length-i) + (a*(cs.length-i)+a) =
          a+1 + (triangle (cs.length-i) + (a+1)*(cs.length-i)) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [he, Nat.pow_add]
      exact Nat.mul_dvd_mul_right hs.1 _)
    rw [combine, combine, Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mod, left, Nat.add_mod (_ * w) (c * combine cs D k * w)]
    have he (x : Nat) : c*x*w = x*(w*c) := by ac_rfl
    rw [he, he (combine cs D k), right]

theorem combine_precision (m : Nat) {C D : Nat → Nat}
    (h : ∀ i, i ≤ m → C i % 2^precision m i = D i % 2^precision m i) :
    combine (shifts m) C 0 % 2^triangle m = combine (shifts m) D 0 % 2^triangle m := by
  have hb : ∀ i, i ≤ m → C i * 2^triangle (m-i) % 2^triangle m =
                                  D i * 2^triangle (m-i) % 2^triangle m := by
    intro i hi
    have hl : triangle (m-i) ≤ triangle m := by
      have hh := Nat.mul_le_mul (Nat.sub_le m i) (Nat.succ_le_succ (Nat.sub_le m i))
      rw [← twice_triangle, ← twice_triangle] at hh
      omega
    have he : 2^triangle m = 2^precision m i * 2^triangle (m-i) := by
      rw [← Nat.pow_add, precision, Nat.sub_add_cancel hl]
    rw [he, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h i hi]
  have he := combine_weighted (shifts m) 0 (multiples_shifts m)
    (C:=C) (D:=D) 0 1 (2^triangle m) (by simpa using hb)
  simpa using he

theorem recover_precision (m t : Nat) (xs : List (Nat × Nat))
    (h : moment xs 0 < 2^triangle m) (ht : t < 2^triangle m)
    (C : Nat → Nat) (he : ∀ i, i ≤ m → C i % 2^precision m i = moment xs i % 2^precision m i) :
    ones xs = t ↔ combine (shifts m) C 0 % 2^triangle m =
      (t * value (shifts m) 1) % 2^triangle m := by
  rw [combine_precision m he]
  exact recover m t xs h ht

theorem seven_precision :
    [1,2,3,4,5,6,7].map (precision 7) = [7,13,18,22,25,27,28] := by decide

#print axioms combine_precision
#print axioms recover_precision
#print axioms seven_precision

end PowerMoments
