import Orbit

/-!
The unrestricted product identity. V and U are respectively the constant
and linear coefficients in the product of x d + M d * T over the input.
The use of erase in the explicit sum is justified by the no-repetition
hypothesis. The modular version of the interval identity is included.
-/
namespace GeneralProduct
open ProductCount Orbit

def V : List Nat → Nat
  | [] => 1
  | d :: ds => x d * V ds

def U : List Nat → Nat
  | [] => 0
  | d :: ds => x d * U ds + M d * V ds

private theorem sum_scale (ys : List Nat) (f : Nat → Nat) (c : Nat) :
    (ys.map (fun y => c * f y)).sum = c * (ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih, Nat.mul_add]

theorem expansion (ds : List Nat) (hn : ds.Nodup) :
    U ds = (ds.map (fun d => M d * V (ds.erase d))).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.nodup_cons] at hn
    rw [U, ih hn.2, List.map_cons, List.sum_cons, List.erase_cons_head, Nat.add_comm,
        ← sum_scale]
    congr 2
    apply List.map_congr_left
    intro e he
    have hne : ¬(d == e) = true := fun h => hn.1 ((beq_iff_eq.mp h).symm ▸ he)
    rw [List.erase_cons_tail hne, V]
    ac_rfl

theorem x_ge (d : Nat) : 2 ≤ x d := Orbit.v_ge _

theorem square_ge (d : Nat) : 4 ≤ x d ^ 2 := Nat.pow_le_pow_left (x_ge d) 2

theorem step_factor {d : Nat} (hd : 3 ≤ d) :
    x (d+1)^2-1 = 4*((x d^2-1)*x d^2) := by
  rw [Orbit.next hd]
  exact Orbit.factor (by have := square_ge d; omega)

theorem previous {d e : Nat} (hd : 3 ≤ d) (hle : d ≤ e) :
    x d^2-1 ∣ x e^2-1 := by
  induction hle with
  | refl => exact Nat.dvd_refl _
  | @step e he ih =>
    rw [step_factor (Nat.le_trans hd he)]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd ih _) _

theorem coprime_self (d : Nat) : (x d^2 - 1).Coprime (x d) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hl hr
  have hh := Nat.dvd_sub (Nat.dvd_trans hr
    (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _ : x d ∣ x d^2)) hl
  have := square_ge d
  rw [show x d^2 - (x d^2-1) = 1 by omega] at hh
  exact Nat.dvd_one.mp hh

theorem coprime_lt {d e : Nat} (hd : 3 ≤ d) (hlt : d < e) : (x d).Coprime (x e) := by
  apply Nat.Coprime.coprime_dvd_left _ (coprime_self e)
  apply Nat.dvd_trans _ (previous (by omega : 3 ≤ d+1) hlt)
  rw [step_factor hd]
  have h : x d ∣ x d^2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd h _) _

theorem pairwise {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) (hne : d ≠ e) :
    (x d).Coprime (x e) := by
  by_cases h : d < e
  · exact coprime_lt hd h
  · exact (coprime_lt he (by omega : e < d)).symm

theorem coprime_V {d : Nat} {ds : List Nat} (hd : 3 ≤ d)
    (hs : ∀ e ∈ ds, 3 ≤ e) (hn : d ∉ ds) : (x d).Coprime (V ds) := by
  induction ds with
  | nil => exact Nat.coprime_one_right _
  | cons e ds ih =>
    rw [V]
    have hne : d ≠ e := fun h => hn (by simp [h])
    exact (pairwise hd (hs e (by simp)) hne).mul_right
      (ih (fun j hj => hs j (by simp [hj])) (fun h => hn (by simp [h])))

theorem two {d : Nat} (hd : 3 ≤ d) : (M d).Coprime 2 := by
  have ht : 2 ∣ 2^d := Nat.pow_dvd_pow 2 (show 1 ≤ d by omega)
  have hp := Nat.two_pow_pos d
  have := Nat.mod_eq_zero_of_dvd ht
  exact Orbit.two_coprime (M d) (by unfold M; omega)

theorem term_dvd {d : Nat} (hd : 3 ≤ d) (hh : Zhou.hit d = true) : M d ∣ x d := by
  have hv := QuadraticLL.primeMersenne hd ((Batch.hit_prime d).mp hh)
  rw [Orbit.s_eq] at hv
  exact (two hd).dvd_of_dvd_mul_left hv

theorem term_gcd {d : Nat} (hd : 3 ≤ d) :
    Nat.gcd (M d) (x d) = if Zhou.hit d then M d else 1 := by
  cases hh : Zhou.hit d with
  | true => exact Nat.gcd_eq_left (term_dvd hd hh)
  | false =>
    have h := Orbit.square_gcd hd
    rw [hh, if_neg (by decide)] at h
    have hc : (M d).Coprime (x d ^ 2) := h
    exact Nat.Coprime.coprime_dvd_right (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) hc

/-- One cancellation step for arbitrary numerators. -/
theorem combine {x y : Nat} (hc : x.Coprime y) (u a : Nat) :
    Nat.gcd (x*u + a*y) (x*y) = Nat.gcd u y * Nat.gcd a x := by
  rw [hc.gcd_mul, Nat.gcd_mul_left_add_left, Nat.gcd_add_mul_right_left,
    hc.symm.gcd_mul_right_cancel, hc.gcd_mul_left_cancel, Nat.mul_comm]

theorem product (ds : List Nat) (hn : ds.Nodup) (hs : ∀ d ∈ ds, 3 ≤ d) :
    Nat.gcd (U ds) (V ds) = R (ds.filter Zhou.hit) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := hs d (by simp)
    have ht : ∀ e ∈ ds, 3 ≤ e := fun e he => hs e (by simp [he])
    rw [List.nodup_cons] at hn
    rw [U, V, combine (coprime_V hd ht hn.1), ih hn.2 ht, term_gcd hd, Nat.mul_comm,
        List.filter_cons]
    split <;> simp [R]

theorem explicit_sum (ds : List Nat) (hn : ds.Nodup) (hs : ∀ d ∈ ds, 3 ≤ d) :
    Nat.gcd (V ds) (ds.map (fun d => M d * V (ds.erase d))).sum =
      R (ds.filter Zhou.hit) := by
  rw [← expansion ds hn, Nat.gcd_comm, product ds hn hs]

/-- It suffices to know a multiple of the desired product in advance. -/
theorem interval_mod (a n m : Nat) (ha : 3 ≤ a)
    (hd : R ((List.range' a n).filter Zhou.hit) ∣ m) :
    Nat.gcd (Nat.gcd m (W a n % m)) ((x (a+n)^2-1) % m) =
      R ((List.range' a n).filter Zhou.hit) := by
  have h (z : Nat) : Nat.gcd m (z % m) = Nat.gcd m z := by
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
  have aux (u v : Nat) : Nat.gcd (Nat.gcd m u) (v % m) = Nat.gcd m (Nat.gcd u v) := by
    rw [Nat.gcd_comm m u, Nat.gcd_assoc, h, ← Nat.gcd_assoc, Nat.gcd_comm u m, Nat.gcd_assoc]
  rw [h, aux, ← Orbit.G, Orbit.interval _ _ ha, Nat.gcd_eq_right hd]

#print axioms expansion
#print axioms previous
#print axioms pairwise
#print axioms term_gcd
#print axioms product
#print axioms explicit_sum
#print axioms interval_mod
end GeneralProduct
