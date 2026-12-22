import SignedOptimum

/-!
# Separation of signed block sums with unequal reference counts

Each nonzero choice has an original weight a, and a reference match
subtracts P from that weight. Integer weights w with r*w = L represent
the reciprocals 1/r over one common denominator. A block has 2*W ≤ L,
where W is the sum of its weights w.

The key estimate is r*a ≤ 2*(P−2*E). It is strict at a reference.
Consequently the original sum on the side with more references lies
strictly below P−2*E. This also covers a single coordinate and r = 2.
-/

namespace SignedOptimum

/-- For each position the r−1 nonreference classes all have weight at
least lo. The remaining class has weight beta. Only the resulting lower
bound on the total P is needed. -/
inductive Distribution (P L : Int) : List Entry → Int → Prop where
  | nil : Distribution P L [] 0
  | cons {e : Entry} {es : List Entry} {w r W : Int} :
      Valid e → 2 ≤ r → (r-1)*e.lo + e.beta ≤ P →
      0 < w → r*w = L → Distribution P L es W →
      Distribution P L (e::es) (w+W)

variable {P E L W : Int} {xs js ys : List Entry} {k m : Nat} {x y : Int}

theorem Distribution.valid (h : Distribution P L xs W) : ∀ e ∈ xs, Valid e := by
  induction h with
  | nil => simp
  | cons v _ _ _ _ _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h'
    · exact v
    · exact ih _ h'

theorem Distribution.perm (h : Distribution P L xs W) (p : xs.Perm ys) :
    Distribution P L ys W := by
  induction p generalizing W with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons v r b w l h => exact .cons v r b w l (ih h)
  | swap =>
    cases h with
    | @cons _ _ w _ _ v r b hw l h =>
      cases h with
      | @cons _ _ u _ S v' r' b' hu l' h' =>
        rw [show w+(u+S) = u+(w+S) by omega]
        exact .cons v' r' b' hu l' (.cons v r b hw l h')
  | trans _ _ ih ih' => exact ih' (ih h)

theorem Distribution.suffix (h : Distribution P L (js++ys) W) :
    ∃ V, Distribution P L ys V ∧ V ≤ W := by
  induction js generalizing W with
  | nil => exact ⟨W,h,Int.le_refl W⟩
  | cons _ _ ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ _ _ hw _ h =>
      obtain ⟨V,hV,hle⟩ := ih h
      exact ⟨V,hV,by omega⟩

/-- The loss in the upper bound is at least two for a reference.
The term (r−2)(2 lo−a) is nonnegative for every admissible choice. -/
theorem position_bound {e : Entry} {r a : Int} (hE : 0 ≤ E) (hv : Valid e)
    (hlo : 2*E+1 ≤ e.lo) (hr : 2 ≤ r) (hP : (r-1)*e.lo + e.beta ≤ P)
    (ha : e.lo ≤ a ∧ a ≤ e.hi ∨ a = e.beta) :
    0 ≤ a ∧ r*a ≤ 2*(P-2*E) ∧ (a = e.beta → r*a+2 ≤ 2*(P-2*E)) := by
  unfold Valid at hv
  have ha' : 0 ≤ a ∧ a ≤ e.lo+1 ∧ a ≤ e.beta+1 := by omega
  have h := Int.mul_nonneg (show 0 ≤ r-2 by omega) (show 0 ≤ 2*e.lo-a by omega)
  have id : 2*((r-1)*e.lo + e.beta - 2*E) - r*a =
      (r-2)*(2*e.lo-a) + 2*(e.lo+e.beta-a) - 4*E := by grind
  omega

private theorem scaled_position {e : Entry} {r w a : Int} (hE : 0 ≤ E) (hv : Valid e)
    (hlo : 2*E+1 ≤ e.lo) (hr : 2 ≤ r) (hP : (r-1)*e.lo + e.beta ≤ P)
    (hw : 0 < w) (hl : r*w = L) (ha : e.lo ≤ a ∧ a ≤ e.hi ∨ a = e.beta) :
    0 ≤ a ∧ a*L ≤ 2*(P-2*E)*w ∧ (a = e.beta → a*L < 2*(P-2*E)*w) := by
  obtain ⟨hn,hb,href⟩ := position_bound hE hv hlo hr hP ha
  have he : a*L = r*a*w := by rw [← hl, ← Int.mul_assoc, Int.mul_comm a r]
  rw [he]
  refine ⟨hn, Int.mul_le_mul_of_nonneg_right hb (by omega), ?_⟩
  intro h
  have := href h
  exact Int.mul_lt_mul_of_pos_right (by omega) hw

#print axioms position_bound

private theorem sum_bound (hE : 0 ≤ E) (hd : Distribution P L xs W)
    (hlo : ∀ e ∈ xs, 2*E+1 ≤ e.lo) (hx : Choice xs k x) :
    0 ≤ x ∧ x*L ≤ 2*(P-2*E)*W ∧ (0 < k → x*L < 2*(P-2*E)*W) := by
  induction hx generalizing W with
  | nil => cases hd; simp
  | @interval e es k a x h₁ h₂ _ ih =>
    cases hd with
    | cons v r b w l h =>
      obtain ⟨hn,hb,_⟩ := scaled_position hE v (hlo e (by simp)) r b w l
        (Or.inl ⟨h₁,h₂⟩)
      obtain ⟨hp,hq,hs⟩ := ih h (fun f hf => hlo f (by simp [hf]))
      rw [Int.add_mul,Int.mul_add]
      omega
  | @reference e es k x _ ih =>
    cases hd with
    | cons v r b w l h =>
      obtain ⟨hn,_,hs⟩ := scaled_position hE v (hlo e (by simp)) r b w l (Or.inr rfl)
      obtain ⟨hp,hq,_⟩ := ih h (fun f hf => hlo f (by simp [hf]))
      have := hs rfl
      rw [Int.add_mul, Int.mul_add]
      omega

private theorem weight_nonneg (h : Distribution P L xs W) : 0 ≤ W := by
  induction h with
  | nil => omega
  | cons => omega

/-- Before the subtraction, every sum is nonnegative. It is strictly
less than P−2*E whenever there is at least one reference match. -/
theorem reference_bound (hE : 0 ≤ E) (hL : 0 < L) (hd : Distribution P L xs W)
    (hw : 2*W ≤ L) (hlo : ∀ e ∈ xs, 2*E+1 ≤ e.lo) (hx : Choice xs k x) :
    0 ≤ x ∧ (0 < k → x < P-2*E) := by
  obtain ⟨hn,_,hs⟩ := sum_bound hE hd hlo hx
  refine ⟨hn, fun hk => ?_⟩
  have ht := hs hk
  have hxL := Int.mul_nonneg hn (Int.le_of_lt hL)
  have hW := weight_nonneg hd
  have hP : 0 ≤ P-2*E := by
    apply Classical.byContradiction
    intro he
    have h := Int.mul_le_mul_of_nonneg_right (show 2*(P-2*E) ≤ 0 by omega) hW
    rw [Int.zero_mul] at h
    omega
  have h := Int.mul_le_mul_of_nonneg_left hw hP
  rw [← Int.mul_assoc,Int.mul_comm (P-2*E) 2] at h
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le ht h) (Int.le_of_lt hL)

#print axioms reference_bound

private theorem ordered (hE : 0 ≤ E) (hy : 0 ≤ y) (hx : 0 < k → x < P-2*E)
    (hn : 0 ≤ x) (hk : m < k) :
    x-P*k + 2*E < y-P*m := by
  have hb := hx (by omega)
  have h := Int.mul_le_mul_of_nonneg_left
    (show (m : Int)+1 ≤ k by omega) (show 0 ≤ P by omega)
  rw [Int.mul_add, Int.mul_one] at h
  omega

/-- In the second choice, the coordinates js become zero and only ys
remain. The positions may be permuted first. The result also holds
between two zero-free choices with unequal reference counts. -/
theorem different_counts (hE : 0 ≤ E) (hL : 0 < L) (hd : Distribution P L xs W)
    (hw : 2*W ≤ L) (hlo : ∀ e ∈ xs, 2*E+1 ≤ e.lo) (hp : xs.Perm (js ++ ys))
    (hx : Choice xs k x) (hy : Choice ys m y) (hne : k ≠ m) :
    2*E < (((x-P*k)-(y-P*m)).natAbs : Int) := by
  obtain ⟨V,hV,hVW⟩ := (hd.perm hp).suffix
  have hlo' (e : Entry) (he : e ∈ ys) : 2*E+1 ≤ e.lo :=
    hlo e (hp.mem_iff.mpr (List.mem_append.mpr (Or.inr he)))
  obtain ⟨hn,hx'⟩ := reference_bound hE hL hd hw hlo hx
  obtain ⟨hn',hy'⟩ := reference_bound hE hL hV (by omega) hlo' hy
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · have := ordered hE hn hy' hn' h
    omega
  · have := ordered hE hn' hx' hn h
    omega

#print axioms different_counts

end SignedOptimum
