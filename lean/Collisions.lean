import Std

/-!
# Two simultaneous character equations

The minor lemma and the frequency multiplicity estimate in *Collisions in
residue tables with small integer or rational labels*. Write a character
of a cyclic group of order n as a power
of a fixed generator of the dual. Its frequency x is an arbitrary integer,
and it is principal exactly when n divides x. The formalization starts with
these frequencies.

The vectors have H entries indexed by 0,...,H-1. Independence after deleting
positions means that the remaining columns have no nontrivial integral
relation. This is the rational condition after clearing denominators.
The condition on n says that its only divisor at most 2 B² is 1, equivalently
that every prime divisor exceeds 2 B². The application takes B = floor(4 C L)
and s = 2 ν. No conjecture about primes or estimate for the character sums
enters this lemma.
-/

namespace Collisions

/-- Independence supplies an actual pair of rows. -/
theorem nonzero_minor {v w : Nat → Int} {keep : Nat → Prop}
    (independent : ∀ x y : Int, (∀ i, keep i → v i * x + w i * y = 0) →
      x = 0 ∧ y = 0) :
    ∃ i j, keep i ∧ keep j ∧ v i * w j - v j * w i ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have vanishes : ∀ i j, keep i → keep j → v i * w j - v j * w i = 0 := by
    intro i j hi hj
    exact Classical.byContradiction fun hne => h ⟨i, j, hi, hj, hne⟩
  have first : ∀ i, keep i → v i * 1 + w i * 0 = 0 := by
    intro i hi
    have rel : ∀ j, keep j → v j * w i + w j * (-v i) = 0 := by
      intro j hj
      rw [Int.mul_neg, Int.mul_comm (w j), ← Int.sub_eq_add_neg]
      exact vanishes j i hj hi
    have zero := (independent (w i) (-v i) rel).2
    omega
  exact absurd (independent 1 0 first).1 (by decide)

/-- Cancellation of a nonzero small determinant modulo n. -/
private theorem cancel {B n : Nat} {d z : Int}
    (rough : ∀ r : Nat, r ∣ n → r ≤ 2 * B ^ 2 → r = 1)
    (hd : d ≠ 0) (hb : d.natAbs ≤ 2 * B ^ 2)
    (hz : (n : Int) ∣ d * z) : (n : Int) ∣ z := by
  have cop : Nat.Coprime n d.natAbs := by
    apply rough _ (Nat.gcd_dvd_left _ _)
    exact Nat.le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Nat.gcd_dvd_right _ _)) hb
  have h := Int.natAbs_dvd_natAbs.mpr hz
  rw [Int.natAbs_natCast, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact cop.dvd_of_dvd_mul_left h

/-- A nonzero minor forces both frequencies to be principal. -/
theorem principal_of_minor {B n : Nat} {a b c d x y : Int}
    (rough : ∀ r : Nat, r ∣ n → r ≤ 2 * B ^ 2 → r = 1)
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B)
    (hc : c.natAbs ≤ B) (hd : d.natAbs ≤ B)
    (hne : a * d - c * b ≠ 0)
    (h₁ : (n : Int) ∣ a * x + b * y)
    (h₂ : (n : Int) ∣ c * x + d * y) :
    (n : Int) ∣ x ∧ (n : Int) ∣ y := by
  have bound : (a * d - c * b).natAbs ≤ 2 * B ^ 2 := by
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.pow_two, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hc hb)
  constructor
  · apply cancel rough hne bound
    have e : (a * d - c * b) * x = d * (a * x + b * y) - b * (c * x + d * y) := by
      grind
    rw [e]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h₁) (Int.dvd_mul_of_dvd_right h₂)
  · apply cancel rough hne bound
    have e : (a * d - c * b) * y = a * (c * x + d * y) - c * (a * x + b * y) := by
      grind
    rw [e]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h₂) (Int.dvd_mul_of_dvd_right h₁)

/-- The minor lemma. The deletion predicate acts on positions, so repeated
rows can be deleted independently. -/
theorem many_nonprincipal {B n H s : Nat} {v w : Nat → Int} {x y : Int}
    (rough : ∀ r : Nat, r ∣ n → r ≤ 2 * B ^ 2 → r = 1)
    (bound : ∀ i, i < H → (v i).natAbs ≤ B ∧ (w i).natAbs ≤ B)
    (independent : ∀ remove : Nat → Bool, (List.range H).countP remove < s →
      ∀ a b : Int, (∀ i, i < H ∧ remove i = false → v i * a + w i * b = 0) →
        a = 0 ∧ b = 0)
    (nonprincipal : ¬ ((n : Int) ∣ x ∧ (n : Int) ∣ y)) :
    s ≤ (List.range H).countP (fun i => decide (¬ (n : Int) ∣ v i * x + w i * y)) := by
  let remove := fun i => decide (¬ (n : Int) ∣ v i * x + w i * y)
  apply Nat.le_of_not_lt
  intro few
  obtain ⟨i, j, hi, hj, hne⟩ := nonzero_minor
    (keep := fun k => k < H ∧ remove k = false) (independent remove few)
  have eqn : ∀ k, remove k = false → (n : Int) ∣ v k * x + w k * y := by
    intro k hk
    exact Classical.not_not.mp (of_decide_eq_false hk)
  exact nonprincipal (principal_of_minor rough
    (bound i hi.1).1 (bound i hi.1).2 (bound j hj.1).1 (bound j hj.1).2
    hne (eqn i hi.2) (eqn j hj.2))


/-- A code into a prescribed list of naturals bounds the size of a set. -/
private theorem inject_length {α : Type} {xs : List α} (code : α → Nat)
    (nodup : xs.Nodup) (inj : ∀ i ∈ xs, ∀ j ∈ xs, code i = code j → i = j)
    (ks : List Nat) (mem : ∀ i ∈ xs, code i ∈ ks) : xs.length ≤ ks.length := by
  induction xs generalizing ks with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    rw [List.nodup_cons] at nodup
    have h := mem head (by simp)
    have sub : ∀ i ∈ tail, i ∈ head :: tail := fun i hi => List.mem_cons_of_mem _ hi
    have hinj : ∀ i ∈ tail, ∀ j ∈ tail, code i = code j → i = j :=
      fun i hi j hj => inj i (sub i hi) j (sub j hj)
    have image : ∀ i ∈ tail, code i ∈ ks.erase (code head) := by
      intro i hi
      apply (List.mem_erase_of_ne _).mpr (mem i (sub i hi))
      intro he
      have eq := inj i (sub i hi) head (by simp) he
      exact nodup.1 (eq ▸ hi)
    have hlen := ih nodup.2 hinj _ image
    have hp := List.length_pos_of_mem h
    rw [List.length_erase_of_mem h] at hlen
    rw [List.length_cons]
    omega

/-- For nonzero a, record y and the quotient on dividing |a| x by n.
The equation fixes the remainder once y is known. -/
private theorem first_frequency {α : Type} {B n : Nat} {a b r : Int}
    (hn : 0 < n) (ha : a ≠ 0) (hB : a.natAbs ≤ B)
    (x y : α → Nat) (xs : List α) (nodup : xs.Nodup)
    (sep : ∀ i j, x i = x j → y i = y j → i = j)
    (sol : ∀ i ∈ xs, x i < n ∧ y i < n ∧ (n : Int) ∣ a * x i + b * y i - r) :
    xs.length ≤ B * n := by
  let q := fun i => a.natAbs * x i / n
  let code := fun i => y i + n * q i
  have hq : ∀ i ∈ xs, q i < B := by
    intro i hi
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (sol i hi).1 (Int.natAbs_pos.mpr ha))
      (Nat.mul_le_mul_right _ hB)
  have mem : ∀ i ∈ xs, code i ∈ List.range (B * n) := by
    intro i hi
    apply List.mem_range.mpr
    have h := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (hq i hi))
    rw [Nat.mul_succ, Nat.mul_comm n B] at h
    unfold code
    have hy := (sol i hi).2.1
    omega
  have inj : ∀ i ∈ xs, ∀ j ∈ xs, code i = code j → i = j := by
    intro i hi j hj he
    have h₁ := sol i hi
    have h₂ := sol j hj
    have hy := congrArg (fun z => z % n) he
    change (y i + n * q i) % n = (y j + n * q j) % n at hy
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h₁.2.1, Nat.mod_eq_of_lt h₂.2.1] at hy
    unfold code at he
    rw [hy] at he
    have eq := Nat.mul_left_cancel hn (Nat.add_left_cancel he)
    have hd : (n : Int) ∣ a * x i - a * x j := by
      have h := Int.dvd_sub h₁.2.2 h₂.2.2
      rw [hy] at h
      have e : a * x i + b * y j - r - (a * x j + b * y j - r) = a * x i - a * x j := by omega
      rw [e] at h
      exact h
    have hd' : (n : Int) ∣ (a.natAbs : Int) * x i - (a.natAbs : Int) * x j := by
      rcases Int.natAbs_eq a with he | he
      · rw [he] at hd
        exact hd
      · have neg := (Int.dvd_neg.mpr hd)
        rw [he, Int.neg_mul, Int.neg_mul] at neg
        have e : -(-((a.natAbs : Int) * x i) - -((a.natAbs : Int) * x j)) =
             (a.natAbs : Int) * x i - (a.natAbs : Int) * x j := by omega
        rw [e] at neg
        exact neg
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod] at hd'
    have rem := Int.ofNat_inj.mp hd'
    have val := Nat.mod_add_div (a.natAbs * x i) n
    unfold q at eq
    rw [rem, eq, Nat.mod_add_div] at val
    exact sep i j (Nat.mul_left_cancel (Int.natAbs_pos.mpr ha) val.symm) hy
  simpa only [List.length_range] using inject_length code nodup inj _ mem

/-- The multiplicity estimate in the second-moment lemma. The pair list may
be any subset of the two character groups, including the restrictions used
in the proof. Only the target frequency r must be nonprincipal. -/
theorem frequency_multiplicity {B n : Nat} {a b r : Int}
    (hn : 0 < n) (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B)
    (hr : ¬ (n : Int) ∣ r)
    (pairs : List (Nat × Nat)) (nodup : pairs.Nodup)
    (reps : ∀ z ∈ pairs, z.1 < n ∧ z.2 < n) :
    pairs.countP (fun z => decide ((n : Int) ∣ a * z.1 + b * z.2 - r)) ≤ B * n := by
  let hit := fun z : Nat × Nat => decide ((n : Int) ∣ a * z.1 + b * z.2 - r)
  let xs := pairs.filter hit
  rw [List.countP_eq_length_filter]
  have nd : xs.Nodup := List.filter_sublist.nodup nodup
  have eqn : ∀ z ∈ xs, z.1 < n ∧ z.2 < n ∧ (n : Int) ∣ a * z.1 + b * z.2 - r := by
    intro z hz
    obtain ⟨hm, hh⟩ := List.mem_filter.mp hz
    exact ⟨(reps z hm).1, (reps z hm).2, of_decide_eq_true hh⟩
  by_cases ha' : a = 0
  · by_cases hb' : b = 0
    · have empty : xs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have bad := (eqn z hz).2.2
        simp only [ha', hb', Int.zero_mul, Int.zero_add, Int.zero_sub, Int.dvd_neg] at bad
        exact hr bad
      change xs.length ≤ _
      rw [empty]
      exact Nat.zero_le _
    · apply first_frequency (b := a) (r := r) hn hb' hb Prod.snd Prod.fst xs nd
      · intro i j h₂ h₁
        exact Prod.ext h₁ h₂
      · intro z hz
        obtain ⟨hx, hy, h⟩ := eqn z hz
        rw [Int.add_comm] at h
        exact ⟨hy, hx, h⟩
  · exact first_frequency (b := b) (r := r) hn ha' ha Prod.fst Prod.snd xs nd
      (fun _ _ h₁ h₂ => Prod.ext h₁ h₂) eqn

#print axioms nonzero_minor
#print axioms principal_of_minor
#print axioms many_nonprincipal
#print axioms frequency_multiplicity

end Collisions
