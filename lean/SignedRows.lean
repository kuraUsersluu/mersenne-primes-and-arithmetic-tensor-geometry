import SignedDetection

/-!
# Signed detection from the lists of class multiplicities

Each row has a reference class and a nonempty list of other nonzero
classes. Repeated multiplicities are allowed. An assignment chooses one
listed class at each position. A zero at a position removes that row.
We prove that taking the minimum and maximum of the nonreference list
preserves exactly the attainable sums and reference counts. This remains
true after any nonempty set of rows is removed, even when distinct rows
have the same minimum, maximum, and reference weight.
-/

namespace SignedOptimum
open SignedParity

/-- The reciprocal of the number of nonzero classes is w/L. -/
structure Row where
  first : Int
  rest : List Int
  reference : Int
  w : Int
deriving DecidableEq

namespace Row

def nonref (q : Row) := q.first :: q.rest
def weights (q : Row) := q.reference :: q.nonref
def r (q : Row) := (q.nonref.length : Int) + 1

theorem nonempty (q : Row) : q.nonref ≠ [] := List.cons_ne_nil _ _

def toEntry (q : Row) : Entry where
  lo := q.nonref.min q.nonempty
  hi := q.nonref.max q.nonempty
  beta := q.reference

/-- All multiplicities are nonnegative, sum to P and differ by at most
one. Reciprocals use one common denominator L. -/
structure Balanced (P L : Int) (q : Row) : Prop where
  nonneg : ∀ a ∈ q.weights, 0 ≤ a
  total : q.weights.sum = P
  close : ∀ a ∈ q.weights, ∀ b ∈ q.weights, a ≤ b+1
  positive : 0 < q.w
  denominator : q.r*q.w = L

variable {P L : Int} {q : Row}

theorem lo_mem (q : Row) : q.toEntry.lo ∈ q.nonref := List.min_mem q.nonempty

theorem hi_mem (q : Row) : q.toEntry.hi ∈ q.nonref := List.max_mem q.nonempty

theorem valid_of_balanced (h : Balanced P L q) : Valid q.toEntry := by
  have hl : q.toEntry.lo ∈ q.weights := List.mem_cons_of_mem _ q.lo_mem
  have hu : q.toEntry.hi ∈ q.weights := List.mem_cons_of_mem _ q.hi_mem
  have hr : q.toEntry.beta ∈ q.weights := List.mem_cons_self ..
  have ha : q.toEntry.lo ≤ q.toEntry.hi := List.min_le_of_mem q.hi_mem
  have hb := h.close _ hu _ hl
  have hc := h.close _ hu _ hr
  have hd := h.close _ hr _ hl
  unfold Valid
  omega

/-- Each integer in the interval is the weight of an actual class.
The two extremes are attained and differ by at most one. -/
theorem mem_iff (h : Balanced P L q) (a : Int) :
    a ∈ q.nonref ↔ q.toEntry.lo ≤ a ∧ a ≤ q.toEntry.hi := by
  constructor
  · exact fun ha => ⟨List.min_le_of_mem ha,List.le_max_of_mem ha⟩
  · intro ha
    have hv := valid_of_balanced h
    unfold Valid at hv
    rcases (show a = q.toEntry.lo ∨ a = q.toEntry.hi by omega) with rfl | rfl
    · exact q.lo_mem
    · exact q.hi_mem

private theorem min_sum (l : List Int) (a : Int) (h : ∀ b ∈ l, a ≤ b) :
    (l.length : Int)*a ≤ l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    rw [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,List.sum_cons]
    omega

theorem total_bound (h : Balanced P L q) :
    (q.r-1)*q.toEntry.lo + q.toEntry.beta ≤ P := by
  have hn := min_sum q.nonref q.toEntry.lo (fun _ ha => List.min_le_of_mem ha)
  have hs := h.total
  rw [weights,List.sum_cons] at hs
  rw [r,Int.add_sub_cancel]
  change _ + q.reference ≤ P
  omega

end Row

variable {rows : List Row} {P L E x y : Int} {k m : Nat}

theorem rows_distribution (h : ∀ q ∈ rows, Row.Balanced P L q) :
    Distribution P L (rows.map Row.toEntry) (rows.map Row.w).sum := by
  induction rows with
  | nil => exact Distribution.nil
  | cons q rows ih =>
    have hb := h q (by simp)
    rw [List.map_cons,List.map_cons,List.sum_cons]
    exact Distribution.cons (Row.valid_of_balanced hb) (by simp [Row.r,Row.nonref]; omega)
      (Row.total_bound hb) hb.positive hb.denominator (ih (fun f hf => h f (by simp [hf])))

theorem rows_nonnegative (h : ∀ q ∈ rows, Row.Balanced P L q) :
    ∀ e ∈ rows.map Row.toEntry, 0 ≤ e.lo := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  exact (h q hq).nonneg _ (List.mem_cons_of_mem _ q.lo_mem)

#print axioms Row.mem_iff
#print axioms rows_distribution
#print axioms rows_nonnegative

/-- The nonreference choice is an index into the original list. A
reference match increments the count even if its weight is repeated. -/
inductive Assignment : List Row → Nat → Int → Prop where
  | nil : Assignment [] 0 0
  | nonreference {q : Row} {qs : List Row} {k : Nat} {x : Int}
      (i : Fin q.nonref.length) : Assignment qs k x →
        Assignment (q::qs) k (q.nonref.get i+x)
  | reference {q : Row} {qs : List Row} {k : Nat} {x : Int} :
      Assignment qs k x → Assignment (q::qs) (k+1) (q.reference+x)

theorem assignment_iff (h : ∀ q ∈ rows, Row.Balanced P L q) :
    Assignment rows k x ↔ Choice (rows.map Row.toEntry) k x := by
  induction rows generalizing k x with
  | nil =>
    constructor
    · intro ha
      cases ha
      exact Choice.nil
    · intro hc
      cases hc
      exact Assignment.nil
  | cons q rows ih =>
    have hb := h q (by simp)
    have ht (f) (hf : f ∈ rows) := h f (by simp [hf])
    rw [List.map_cons]
    constructor
    · intro ha
      cases ha with
      | nonreference i ha =>
        obtain ⟨hl,hu⟩ := (Row.mem_iff hb _).mp (List.get_mem _ i)
        exact Choice.interval hl hu ((ih ht).mp ha)
      | reference ha => exact Choice.reference ((ih ht).mp ha)
    · intro hc
      cases hc with
      | interval hl hu hc =>
        obtain ⟨i,rfl⟩ := List.get_of_mem ((Row.mem_iff hb _).mpr ⟨hl,hu⟩)
        exact Assignment.nonreference i ((ih ht).mpr hc)
      | reference hc => exact Assignment.reference ((ih ht).mpr hc)

/-- Lift the permutation by selecting and removing one original row at
each step. No injectivity of toEntry is required. -/
private theorem lift_perm {entries : List Entry}
    (hp : (rows.map Row.toEntry).Perm entries) :
    ∃ qs, rows.Perm qs ∧ qs.map Row.toEntry = entries := by
  induction entries generalizing rows with
  | nil => exact ⟨rows,List.Perm.refl _,List.perm_nil.mp hp⟩
  | cons e es ih =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_cons_self ..))
    have hr := List.perm_cons_erase hq
    have hs := (hr.map Row.toEntry).symm.trans hp
    rw [List.map_cons] at hs
    obtain ⟨qs,hp',he⟩ := ih hs.cons_inv
    exact ⟨q::qs,hr.trans (hp'.cons q),by rw [List.map_cons,he]⟩

theorem omitted_iff (h : ∀ q ∈ rows, Row.Balanced P L q) :
    (∃ js ys : List Row, js ≠ [] ∧ rows.Perm (js ++ ys) ∧ Assignment ys m y) ↔
    (∃ js ys : List Entry, js ≠ [] ∧ (rows.map Row.toEntry).Perm (js ++ ys) ∧
      Choice ys m y) := by
  constructor
  · rintro ⟨js,ys,hj,hp,ha⟩
    have hy (q) (hq : q ∈ ys) := h q (hp.mem_iff.mpr (List.mem_append.mpr (.inr hq)))
    exact ⟨js.map Row.toEntry,ys.map Row.toEntry,by simp [hj],
      by simpa only [List.map_append] using hp.map Row.toEntry,(assignment_iff hy).mp ha⟩
  · rintro ⟨js,ys,hj,hp,hc⟩
    obtain ⟨qs,hqs,he⟩ := lift_perm hp
    obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp he
    have hb (q) (hq : q ∈ b) := h q (hqs.mem_iff.mpr (List.mem_append.mpr (.inr hq)))
    exact ⟨a,b,by intro hn; subst a; exact hj rfl,hqs,(assignment_iff hb).mpr hc⟩

#print axioms assignment_iff
#print axioms omitted_iff

/-- A single decoder on integers must give the correct answer for all
assignments of classes, all zero sets, and all allowed errors. -/
def RowDecoder (rows : List Row) (P E : Int) : Prop :=
  ∃ f : Int → Bool,
    (∀ (k : Nat) (x u : Int), Assignment rows k x → -E ≤ u → u ≤ E →
      f (x-P*k+u) = true) ∧
    (∀ (js ys : List Row), js ≠ [] → rows.Perm (js ++ ys) →
      ∀ (m : Nat) (y v : Int), Assignment ys m y → -E ≤ v → v ≤ E →
        f (y-P*m+v) = false)

theorem row_decoder_iff (h : ∀ q ∈ rows, Row.Balanced P L q) :
    RowDecoder rows P E ↔ Detects (rows.map Row.toEntry) P E := by
  rw [decoder]
  constructor
  · rintro ⟨f,hf,hg⟩
    refine ⟨f,fun k x u hc => hf k x u ((assignment_iff h).mpr hc),?_⟩
    intro js ys hj hp m y v hc
    obtain ⟨a,b,ha,hp',hb⟩ := (omitted_iff h).mpr ⟨js,ys,hj,hp,hc⟩
    exact hg a b ha hp' m y v hb
  · rintro ⟨f,hf,hg⟩
    refine ⟨f,fun k x u ha => hf k x u ((assignment_iff h).mp ha),?_⟩
    intro js ys hj hp m y v ha
    obtain ⟨a,b,ha',hp',hb⟩ := (omitted_iff h).mp ⟨js,ys,hj,hp,ha⟩
    exact hg a b ha' hp' m y v hb

/-- The signed detection criterion on the original class lists.
In the exceptional zero-error case the second branch is the parity test. -/
theorem rows_classification (hE : 0 ≤ E) (hL : 0 < L)
    (h : ∀ q ∈ rows, Row.Balanced P L q) (hw : 2*(rows.map Row.w).sum ≤ L) :
    RowDecoder rows P E ↔
      let xs := rows.map Row.toEntry
      ((0 < E ∨ flexible xs) ∧ Test xs E (best xs)) ∨
        (E = 0 ∧ (∀ e ∈ xs, Extreme e) ∧ ¬parityFailure xs) := by
  rw [row_decoder_iff h]
  exact classification hE hL (rows_distribution h) hw (rows_nonnegative h)

#print axioms row_decoder_iff
#print axioms rows_classification

end SignedOptimum
