import Early

/-!
A checked interval [a,a+n). Every position has a hint d.
  d = 0 keeps the exponent for a separate proof.
  1 < d < p and d | p rejects a composite exponent.
  1 < d < 2^p-1 and 2^p % d = 1 supplies a proper factor.
An invalid hint keeps the index, so it cannot lose any prime.
-/
namespace Segments
open Zhou

def seg (a n : Nat) : Nat := (List.range' a n).countP hit

def reject (p d : Nat) : Bool :=
  decide (1 < d) &&
    ((decide (d < p) && (p % d == 0)) ||
     (decide (d < 2^p - 1) && (2^p % d == 1)))

def keep : Nat → List Nat → List Nat
  | _, [] => []
  | a, d :: ds =>
      if reject a d then keep (a+1) ds else a :: keep (a+1) ds

theorem factor_exponent {p d : Nat} (h1 : 1 < d) (hlt : d < p) (hd : d ∣ p) :
    M d ∣ M p ∧ 2 ≤ M d ∧ M d < M p := by
  have hpow : 4 ≤ 2^d := Nat.pow_le_pow_right (show 0 < 2 by decide) h1
  have hl := Nat.pow_lt_pow_right (show 1 < 2 by decide) hlt
  have hmod : 2^d % M d = 1 := by
    rw [Nat.mod_eq_sub_mod (show 2^d ≥ M d by unfold M; omega)]
    rw [show 2^d-M d = 1 by unfold M; omega, Nat.mod_eq_of_lt (by unfold M; omega)]
  have hm : 2^p % M d = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, Nat.pow_mul, Nat.pow_mod, hmod, Nat.one_pow, Nat.mod_eq_of_lt (by unfold M; omega)]
  have h := Nat.dvd_sub_mod (n := M d) (2^p)
  rw [hm] at h
  exact ⟨h, by unfold M; omega, by unfold M; omega⟩

theorem reject_sound {p d : Nat} (h : reject p d = true) : hit p = false := by
  apply Bool.eq_false_iff.mpr
  intro hp
  have hh := ((hit_iff _).mp hp).2
  simp only [reject, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨h1, ⟨hlt,hm⟩ | ⟨hlt,hm⟩⟩
  · obtain ⟨hd,hl,hu⟩ := factor_exponent h1 hlt (Nat.dvd_of_mod_eq_zero hm)
    exact hh _ hu hl hd
  · have hd := Nat.dvd_sub_mod (n := d) (2^p)
    rw [hm] at hd
    exact hh d hlt h1 hd

theorem seg_keep (a : Nat) (ds : List Nat) :
    seg a ds.length = (keep a ds).countP hit := by
  unfold seg
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons, List.range'_succ, List.countP_cons, ih, keep]
    cases h : reject a d with
    | true => simp [reject_sound h]
    | false => simp [List.countP_cons]

theorem checked {a n c : Nat} {ws xs : List Nat}
    (hlen : ws.length = n) (hkeep : keep a ws = xs) (hc : xs.countP hit = c) :
    seg a n = c := by
  rw [← hlen, seg_keep, hkeep, hc]

theorem nil : ([] : List Nat).countP hit = 0 := rfl

theorem step {p c : Nat} {b : Bool} {ps : List Nat}
    (hp : hit p = b) (hs : ps.countP hit = c) :
    (p :: ps).countP hit = c + (if b then 1 else 0) := by
  rw [List.countP_cons, hp, hs]

theorem join {a m n u v : Nat} (left : seg a m = u)
    (right : seg (a+m) n = v) : seg a (m+n) = u+v := by
  unfold seg at *
  rw [← List.range'_append_1, List.countP_append, left, right]

theorem third (h : seg 257 65279 = 15) : count 3 = 15 := h

theorem four (h : seg 257 65279 = 15) : ∀ j, j ≤ 3 → count j = target j := by
  intro j hj
  by_cases h2 : j ≤ 2
  · exact Early.first_three j h2
  · have : j = 3 := by omega
    subst j
    exact third h

#print axioms factor_exponent
#print axioms reject_sound
#print axioms seg_keep
#print axioms checked
#print axioms nil
#print axioms step
#print axioms join
#print axioms third
#print axioms four

end Segments

