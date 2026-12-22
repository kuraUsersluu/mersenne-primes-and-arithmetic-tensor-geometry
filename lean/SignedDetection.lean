import SignedRange
import SignedSeparation
import SignedParity

/-!
# Detection from a signed block sum with additive integer errors

One compares the full list of nonzero choices with a target obtained by
removing a nonempty set of positions. The two targets may use different
nonzero symbols and different numbers of references. The subtraction
at every reference is the full integer P. All errors are integers.
-/
namespace SignedOptimum
open SignedParity

def Detects (xs : List Entry) (P E : Int) : Prop :=
  ∀ (js ys : List Entry), js ≠ [] → xs.Perm (js ++ ys) →
    ∀ (k m : Nat) (x y : Int), Choice xs k x → Choice ys m y →
      ∀ (u v : Int), -E ≤ u → u ≤ E → -E ≤ v → v ≤ E →
        x-P*k+u ≠ y-P*m+v

/-- A decoder returns true when no position is zero. -/
theorem decoder (xs : List Entry) (P E : Int) : Detects xs P E ↔
    ∃ f : Int → Bool,
      (∀ (k : Nat) (x u : Int), Choice xs k x → -E ≤ u → u ≤ E →
        f (x-P*k+u) = true) ∧
      (∀ (js ys : List Entry), js ≠ [] → xs.Perm (js ++ ys) →
        ∀ (m : Nat) (y v : Int), Choice ys m y → -E ≤ v → v ≤ E →
          f (y-P*m+v) = false) := by
  classical
  constructor
  · intro h
    let pred (a : Int) := ∃ (k : Nat) (x u : Int), Choice xs k x ∧ -E ≤ u ∧
        u ≤ E ∧ x-P*k+u = a
    refine ⟨fun a => decide (pred a),?_,?_⟩
    · intro k x u hx hl hu
      exact decide_eq_true ⟨k,x,u,hx,hl,hu,rfl⟩
    · intro js ys hj hp m y v hy hv1 hv2
      apply decide_eq_false
      rintro ⟨k,x,u,hx,hu1,hu2,he⟩
      exact h js ys hj hp k m x y hx hy u v hu1 hu2 hv1 hv2 he
  · rintro ⟨f,hf,hg⟩ js ys hj hp k m x y hx hy u v hu1 hu2 hv1 hv2 he
    have h := hf k x u hx hu1 hu2
    rw [he,hg js ys hj hp m y v hy hv1 hv2] at h
    contradiction

variable {xs : List Entry} {P E L W : Int}

/-- Equal reference counts are enough for the error test. Nonnegative
weights and the bound on the sum of the reciprocal sizes are used here. -/
theorem reduce_counts (hE : 0 ≤ E) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L) (hn : ∀ e ∈ xs, 0 ≤ e.lo) :
    Detects xs P E ↔ EqualCounts xs E := by
  constructor
  · intro h js ys hj hp k x y hx hy
    apply Classical.byContradiction
    intro hh
    let u := max (-E) (y-x-E)
    let v := x-y+u
    have hr : -E ≤ u ∧ u ≤ E ∧ -E ≤ v ∧ v ≤ E := by
      unfold v u
      omega
    apply h js ys hj hp k k x y hx hy u v hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    unfold v
    omega
  · intro h js ys hj hp k m x y hx hy u v hu1 hu2 hv1 hv2 he
    by_cases hkm : k = m
    · subst m
      have := h js ys hj hp k x y hx hy
      omega
    have := different_counts hE hL hd hw (nonreference hd.valid hn h) hp hx hy hkm
    omega

theorem signed_test (hE : 0 ≤ E) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L) (hn : ∀ e ∈ xs, 0 ≤ e.lo)
    (hf : 0 < E ∨ flexible xs) :
    Detects xs P E ↔ Test xs E (best xs) :=
  (reduce_counts hE hL hd hw hn).trans (equal_iff hd.valid hn hE hf)

theorem three_tests (hE : 0 ≤ E) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L) (hn : ∀ e ∈ xs, 0 ≤ e.lo)
    (hf : 0 < E ∨ flexible xs) :
    Detects xs P E ↔ ∃ z : Int, -1 ≤ z ∧ z ≤ 1 ∧ Test xs E z := by
  constructor
  · exact fun hh => ⟨best xs,(best_range xs).1,(best_range xs).2,
      (signed_test hE hL hd hw hn hf).mp hh⟩
  · rintro ⟨_,_,_,ht⟩
    exact (reduce_counts hE hL hd hw hn).mpr (enough hd.valid hE ht)

def parityFailure (xs : List Entry) : Prop :=
  ∃ (js ys : List Entry), Small js ∧ xs.Perm (js ++ ys) ∧
      total js ≤ 2 * ((min (light xs) (heavy ys) : Nat) : Int)

theorem parity_test (hL : 0 < L) (hd : Distribution P L xs W)
    (hw : 2*W ≤ L) (hx : ∀ e ∈ xs, Extreme e) :
    Detects xs P 0 ↔ ¬parityFailure xs := by
  rw [reduce_counts (Int.le_refl 0) hL hd hw (fun e he => (hx e he).1)]
  unfold parityFailure
  rw [← SignedParity.criterion hx]
  constructor
  · rintro h ⟨js,ys,k,x,hj,hp,hx',hy'⟩
    have := h js ys hj hp k x x hx' hy'
    omega
  · intro h js ys hj hp k x y hx' hy'
    by_cases he : x = y
    · subst y
      exact False.elim (h ⟨js,ys,k,x,hj,hp,hx',hy'⟩)
    omega

/-- In the only remaining case all nonreference weights agree at each
position and the reference weight is uniquely highest or lowest. -/
theorem classification (hE : 0 ≤ E) (hL : 0 < L)
    (hd : Distribution P L xs W) (hw : 2*W ≤ L) (hn : ∀ e ∈ xs, 0 ≤ e.lo) :
    Detects xs P E ↔
      ((0 < E ∨ flexible xs) ∧ Test xs E (best xs)) ∨
      (E = 0 ∧ (∀ e ∈ xs, Extreme e) ∧ ¬parityFailure xs) := by
  constructor
  · intro h
    by_cases hf : 0 < E ∨ flexible xs
    · exact Or.inl ⟨hf,(signed_test hE hL hd hw hn hf).mp h⟩
    have h0 : E = 0 := by omega
    subst E
    have he : ∀ e ∈ xs, Extreme e := by
      intro e hm
      have hv := hd.valid e hm
      have ht := hn e hm
      have hf' : ¬ (e.lo < e.hi ∨ (e.lo = e.hi ∧ e.lo = e.beta)) :=
        fun hh => hf (Or.inr ⟨e,hm,hh⟩)
      unfold Valid at hv
      unfold Extreme
      omega
    exact Or.inr ⟨rfl,he,(parity_test hL hd hw he).mp h⟩
  · rintro (⟨hf,ht⟩|⟨rfl,hx,ht⟩)
    · exact (signed_test hE hL hd hw hn hf).mpr ht
    · exact (parity_test hL hd hw hx).mpr ht

#print axioms decoder
#print axioms reduce_counts
#print axioms signed_test
#print axioms three_tests
#print axioms parity_test
#print axioms classification

end SignedOptimum
