import SignedRows

/-!
# Explicit decoding from the signed integer

Given an observation, first recover the reference count. The same
threshold works for every nonempty set of omitted positions. In the
exceptional case only one possible number of heavy references remains.
-/
namespace SignedOptimum
open SignedParity

def references (P E Y : Int) : Nat := (-((Y+E)/P)).toNat

theorem read_count {P E x u : Int} {k : Nat} (hP : 0 < P)
    (hb : 0 ≤ x ∧ (0 < k → x < P-2*E)) (hl : -E ≤ u) (hu : u ≤ E) :
    references P E (x-P*k+u) = k := by
  unfold references
  by_cases hk : k = 0
  · subst k
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    have he := Int.ediv_nonneg (show 0 ≤ x+u+E by omega) (Int.le_of_lt hP)
    omega
  have hg := hb.2 (by omega)
  have hz := Int.ediv_eq_zero_of_lt (show 0 ≤ x+u+E by omega) (show x+u+E < P by omega)
  rw [show x-P*k+u+E = (x+u+E)+P*(-(k:Int)) by rw [Int.mul_neg]; omega,
      Int.add_mul_ediv_left _ _ (by omega : P ≠ 0), hz]
  omega

def threshold (xs : List Entry) (P E z Y : Int) : Bool :=
  decide (lower z xs - E ≤ Y + (P-z)*references P E Y)

def parityRead (xs : List Entry) (P Y : Int) : Bool :=
  let k := references P 0 Y
  let h := ((Y+P*k-total xs+k)/2).toNat
  decide (h ≤ k ∧ h ≤ heavy xs ∧ k-h ≤ light xs ∧
    Y+P*k = total xs + 2*(h:Int) - k)

theorem parityRead_iff (xs : List Entry) (P Y : Int)
    (hx : ∀ e ∈ xs, Extreme e) :
    parityRead xs P Y = true ↔
    Choice xs (references P 0 Y) (Y+P*references P 0 Y) := by
  simp only [parityRead,decide_eq_true_eq,feasible hx]
  constructor
  · intro ha
    exact ⟨_,ha⟩
  · rintro ⟨h,ha,hb,hc,hd⟩
    have hh : ((Y+P*references P 0 Y-total xs+references P 0 Y)/2).toNat = h := by omega
    rw [hh]
    exact ⟨ha,hb,hc,hd⟩

/-- A decoder for all blocks for which detection is possible. At a
successful threshold we can dispense with the parity check. -/
def readSigned (xs : List Entry) (P E Y : Int) : Bool :=
  let z := best xs
  if xs.all (fun e => decide (width xs z + 2*E < max e.hi (e.beta-z))) then
    threshold xs P E z Y
  else parityRead xs P Y

def Correct (xs : List Entry) (P E : Int) (f : Int → Bool) : Prop :=
  (∀ (k : Nat) (x u : Int), Choice xs k x → -E ≤ u → u ≤ E →
    f (x-P*k+u) = true) ∧
  (∀ (js ys : List Entry), js ≠ [] → xs.Perm (js ++ ys) →
    ∀ (m : Nat) (y v : Int), Choice ys m y → -E ≤ v → v ≤ E →
      f (y-P*m+v) = false)

variable {P E L W z : Int} {xs : List Entry}

theorem read_threshold (hP : 0 < P) (hE : 0 ≤ E) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L)
    (hn : ∀ e ∈ xs, 0 ≤ e.lo) (ht : Test xs E z) :
    Correct xs P E (threshold xs P E z) := by
  have hlo := nonreference hd.valid hn (enough hd.valid hE ht)
  constructor
  · intro k x u hx hl hu
    have hc := read_count hP (reference_bound hE hL hd hw hlo hx) hl hu
    have hb := (choice_bounds hx z).1
    unfold threshold
    rw [hc,Int.sub_mul]
    apply decide_eq_true
    omega
  · intro js ys hj hp m y v hy hl hu
    obtain ⟨V,hV,hVW⟩ := (hd.perm hp).suffix
    have hg (e : Entry) (he : e ∈ ys) : 2*E+1 ≤ e.lo :=
      hlo e (hp.mem_iff.mpr (by simp [he]))
    have hc := read_count hP (reference_bound hE hL hV (by omega) hg hy) hl hu
    have hb := (choice_bounds hy z).2
    have hm := missed_upper hd.valid hE ht hj hp
    unfold threshold
    rw [hc,Int.sub_mul]
    apply decide_eq_false
    omega

theorem read_parity (hP : 0 < P) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L)
    (hx : ∀ e ∈ xs, Extreme e) (ht : ¬parityFailure xs) :
    Correct xs P 0 (parityRead xs P) := by
  have he := (parity_test hL hd hw hx).mpr ht
  have hn : ∀ e ∈ xs, 0 ≤ e.lo := fun e hm => (hx e hm).1
  have hc := (reduce_counts (Int.le_refl 0) hL hd hw hn).mp he
  have hlo := nonreference hd.valid hn hc
  constructor
  · intro k x u h hl hu
    have hk := read_count hP (reference_bound (Int.le_refl 0) hL hd hw hlo h) hl hu
    apply (parityRead_iff xs P _ hx).mpr
    rw [hk,show x-P*k+u+P*k=x by omega]
    exact h
  · intro js ys hj hp m y v hy hl hu
    cases heq : parityRead xs P (y-P*m+v) with
    | false => rfl
    | true =>
      have h := (parityRead_iff xs P _ hx).mp heq
      apply False.elim
      apply he js ys hj hp _ m _ y h hy 0 v (by omega) (by omega) hl hu
      omega

theorem read_correct (hP : 0 < P) (hE : 0 ≤ E) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L)
    (hn : ∀ e ∈ xs, 0 ≤ e.lo) (h : Detects xs P E) :
    Correct xs P E (readSigned xs P E) := by
  have hc := (classification hE hL hd hw hn).mp h
  by_cases ht : Test xs E (best xs)
  · have he : readSigned xs P E = threshold xs P E (best xs) := by
      funext y
      simp only [readSigned,List.all_eq_true,decide_eq_true_eq]
      exact if_pos ht
    rw [he]
    exact read_threshold hP hE hL hd hw hn ht
  · have he : readSigned xs P E = parityRead xs P := by
      funext y
      simp only [readSigned,List.all_eq_true,decide_eq_true_eq]
      exact if_neg ht
    rw [he]
    rcases hc with ⟨_,hx⟩|⟨h0,hx,hf⟩
    · exact False.elim (ht hx)
    · subst E
      exact read_parity hP hL hd hw hx hf

#print axioms read_count
#print axioms parityRead_iff
#print axioms read_threshold
#print axioms read_parity
#print axioms read_correct

end SignedOptimum
