import Std

/-!
# A grid with no zero query and a fixed diagonal restriction

This is the finite group calculation in the first theorem of
*Counting zeros from grids of nonzero residue classes*.
At each index q the two interval lengths are a q and b q, both at
least two. The order is their sum. A row contributes x and a column
contributes y+1. We use the integer representatives of the sums.
The theorem `avoidsZero` proves that reduction modulo the order changes
none of these representatives.

The entries in `table` are the centered rational responses, with every
coordinate contributing to every entry. The linear maps use the base
point and the points which vary a single coordinate. The theorems
below concern these class vectors, before lifting them to integer
labels by the Chinese remainder theorem.
-/

namespace GridDiagonal

/-- Sum over 0,...,n-1 with counting measure. -/
def total : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem total_add (n : Nat) (f g : Nat → Rat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total,Rat.add_zero]
  | succ n ih => rw [total, total, total, ih]; grind

private theorem total_mul (n : Nat) (f : Nat → Rat) (c : Rat) :
    total n (fun i => f i * c) = total n f * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Rat.add_mul]

private theorem mul_total (n : Nat) (f : Nat → Rat) (c : Rat) :
    c * total n f = total n (fun i => c * f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, Rat.mul_add, ih]

private theorem total_congr (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem total_nonneg (n : Nat) {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    exact Rat.add_nonneg (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem le_total (n : Nat) {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i)
    {j : Nat} (hj : j < n) : f j ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    have h' : ∀ i, i < n → 0 ≤ f i := fun i hi => h i (by omega)
    by_cases hnj : j = n
    · subst j
      have := total_nonneg n h'
      grind
    · have := ih h' (by omega)
      have := h n (by omega)
      grind

def sign (i : Nat) : Rat := if i%2 = 0 then 1 else -1

/-- Alternate the signs, and subtract one at position 1 for an odd length. -/
def weight (a i : Nat) : Rat := sign i + (if a%2 = 1 ∧ i = 1 then -1 else 0)

private theorem alternating (n : Nat) :
    total n sign = if n%2 = 0 then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih, sign]
    split <;> split <;> first | omega | grind

private theorem correction (a n : Nat) (hn : 2 ≤ n) :
    total n (fun i => if a%2 = 1 ∧ i = 1 then -1 else 0) =
      if a%2 = 1 then -1 else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 1
    · subst n; simp [total, Rat.zero_add]
    · rw [total, ih (by omega)]
      simp [h, Rat.add_zero]

theorem weight_sum (a : Nat) (ha : 2 ≤ a) : total a (weight a) = 0 := by
  unfold weight
  rw [total_add, alternating, correction a a ha]
  split <;> split <;> first | omega | grind

def weighted (a : Nat) (f : Nat → Rat) : Rat :=
  total a fun i => weight a i * f i

private theorem weighted_const (a : Nat) (ha : 2 ≤ a) (c : Rat) :
    weighted a (fun _ => c) = 0 := by
  rw [weighted, total_mul, weight_sum a ha, Rat.zero_mul]

private theorem weighted_add (a : Nat) (f g : Nat → Rat) :
    weighted a (fun i => f i + g i) = weighted a f + weighted a g := by
  simp only [weighted, Rat.mul_add, total_add]

def project (a b : Nat) (f : Nat → Nat → Rat) : Rat :=
  weighted a fun x => weighted b fun y => f x y

private theorem project_add (a b : Nat) (f g : Nat → Nat → Rat) :
    project a b (fun x y => f x y + g x y) = project a b f + project a b g := by
  simp only [project, weighted_add]

def coefficient (a b t : Nat) : Rat :=
  project a b fun x y => if x+y+1 = t then 1 else 0

private theorem sign_add (i j : Nat) : sign (i+j) = sign i * sign j := by
  unfold sign
  split <;> split <;> split <;> first | omega | grind

private theorem contribution (a b t x y : Nat) (h : x+y+1 = t) :
    1 ≤ sign (t-1) * (weight a x * (weight b y * (if x+y+1 = t then 1 else 0))) := by
  rw [if_pos h, ← h, Nat.add_sub_cancel, sign_add]
  unfold weight sign
  split <;> split <;> split <;> split <;> first | omega | grind

/-- No cancellation occurs on a nonzero sum. In particular the absolute
value of the output at such a sum is at least one. -/
theorem coefficient_bound (a b t : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ht : 0 < t) (ht' : t < a+b) : 1 ≤ sign (t-1) * coefficient a b t := by
  simp only [coefficient, project, weighted, mul_total]
  have hnn (i j : Nat) :
      0 ≤ sign (t-1) * (weight a i * (weight b j * (if i+j+1 = t then 1 else 0))) := by
    by_cases h : i+j+1 = t
    · exact Rat.le_trans (by decide : (0:Rat) ≤ 1) (contribution a b t i j h)
    · simp [h]
  let x := min (a-1) (t-1)
  let y := t-1-x
  have hx : x < a := by unfold x; omega
  have hy : y < b := by unfold y x; omega
  have hxy : x+y+1 = t := by unfold y x; omega
  refine Rat.le_trans ?_ (le_total a (fun i _ => total_nonneg b (fun j _ => hnn i j)) hx)
  exact Rat.le_trans (contribution a b t x y hxy) (le_total b (fun j _ => hnn x j) hy)

theorem coefficient_zero_iff (a b t : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ht : t < a+b) : coefficient a b t = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_cases h0 : t = 0
    · exact h0
    · have := coefficient_bound a b t ha hb (by omega) ht
      rw [h, Rat.mul_zero] at this
      exact absurd this (by decide)
  · rintro rfl
    simp only [coefficient, project, Nat.succ_ne_zero, if_false]
    rw [weighted_const a ha]

variable {ι : Type} [DecidableEq ι]

/-- The common base point is none. All other points change one coordinate. -/
abbrev Point (ι : Type) := Option (ι × Nat)

def point (q : ι) (x : Nat) : Point ι := if x = 0 then none else some (q,x)

def value (u : Point ι) (q : ι) : Nat :=
  match u with
  | none => 0
  | some (r,x) => if q = r then x else 0

private theorem value_point (q r : ι) (x : Nat) :
    value (point r x) q = if q = r then x else 0 := by
  by_cases h : x = 0 <;> simp [point, h, value]

def points (qs : List ι) (a : ι → Nat) : List (Point ι) :=
  none :: qs.flatMap fun q => (List.range (a q-1)).map fun i => some (q,i+1)

omit [DecidableEq ι] in
theorem sideLength (qs : List ι) (a : ι → Nat) :
    (points qs a).length = 1 + (qs.map (fun q => a q-1)).sum := by
  induction qs with
  | nil => simp [points]
  | cons q qs ih =>
    simp [points] at ih ⊢
    omega

omit [DecidableEq ι] in
private theorem used (qs : List ι) (a : ι → Nat) {q : ι} (hq : q ∈ qs)
    {x : Nat} (hx : x < a q) : point q x ∈ points qs a := by
  cases x with
  | zero => simp [point, points]
  | succ x =>
    simp only [point, Nat.succ_ne_zero, if_false, points, List.mem_cons]
    exact Or.inr (List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr
      ⟨x,List.mem_range.mpr (by omega),rfl⟩⟩)

private theorem in_range (qs : List ι) (a : ι → Nat) {u : Point ι} (hu : u ∈ points qs a)
    (q : ι) (ha : 2 ≤ a q) : value u q < a q := by
  rw [points, List.mem_cons] at hu
  rcases hu with rfl|hu
  · simp [value]; omega
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hx
  simp only [value]
  split
  · subst r; omega
  · omega

theorem avoidsZero (qs : List ι) (a b : ι → Nat) {u v : Point ι}
    (hu : u ∈ points qs a) (hv : v ∈ points qs b)
    (q : ι) (ha : 2 ≤ a q) (hb : 2 ≤ b q) :
    1 ≤ value u q + value v q + 1 ∧ value u q + value v q + 1 < a q + b q := by
  have := in_range qs a hu q ha
  have := in_range qs b hv q hb
  omega

/-- The centered local indicator and the whole table of sums. -/
def entry (a b c : ι → Nat) (q : ι) (u v : Point ι) : Rat :=
  (if value u q + value v q + 1 = c q then 1 else 0) + -(1 / ((a q + b q : Nat) : Rat))

def table (a b c : ι → Nat) : List ι → Point ι → Point ι → Rat
  | [], _, _ => 0
  | q::qs, u, v => entry a b c q u v + table a b c qs u v

/-- Row q and column r of the two fixed linear maps. -/
def restrict (a b : ι → Nat) (B : Point ι → Point ι → Rat) (q r : ι) : Rat :=
  project (a q) (b r) fun x y => B (point q x) (point r y)

omit [DecidableEq ι] in
theorem reads_only_grid (qs : List ι) (a b : ι → Nat) {q r : ι} (hq : q ∈ qs) (hr : r ∈ qs)
    {B B' : Point ι → Point ι → Rat}
    (h : ∀ u ∈ points qs a, ∀ v ∈ points qs b, B u v = B' u v) :
    restrict a b B q r = restrict a b B' q r := by
  unfold restrict project weighted
  apply total_congr
  intro i hi
  apply congrArg (weight (a q) i * ·)
  apply total_congr
  intro j hj
  exact congrArg (weight (b r) j * ·) (h _ (used qs a hq hi) _ (used qs b hr hj))

private theorem local_image (a b c : ι → Nat) (q r i : ι) (ha : 2 ≤ a q) (hb : 2 ≤ b r) :
    restrict a b (entry a b c i) q r =
      if i = q ∧ i = r then coefficient (a q) (b r) (c q) else 0 := by
  simp only [restrict, entry, value_point, project_add]
  by_cases hi : i = q
  · subst i
    by_cases h : q = r
    · subst r
      simp only [if_true, and_self, coefficient, project, weighted_const _ ha, Rat.add_zero]
    · simp [h, project, weighted_const _ hb, weighted_const _ ha, Rat.add_zero]
  · simp [hi, project, weighted_const _ ha, Rat.add_zero]

/-- The restriction is exactly diagonal for every target. -/
theorem diagonal (qs : List ι) (hqs : qs.Nodup) (a b c : ι → Nat)
    (q r : ι) (ha : 2 ≤ a q) (hb : 2 ≤ b r) :
    restrict a b (table a b c qs) q r =
      if q = r ∧ q ∈ qs then coefficient (a q) (b r) (c q) else 0 := by
  induction qs with
  | nil => simp [table, restrict, project, weighted_const _ ha]
  | cons i qs ih =>
    rw [List.nodup_cons] at hqs
    have add : restrict a b (table a b c (i::qs)) q r =
        restrict a b (entry a b c i) q r + restrict a b (table a b c qs) q r := by
      simp only [restrict, table, project_add]
    rw [add, local_image a b c q r i ha hb, ih hqs.2]
    simp only [List.mem_cons]
    grind

/-- Reading a diagonal zero detects exactly a zero target coordinate. -/
theorem detects_zero (qs : List ι) (hqs : qs.Nodup) (a b c : ι → Nat)
    (q : ι) (hq : q ∈ qs) (ha : 2 ≤ a q) (hb : 2 ≤ b q) (hc : c q < a q + b q) :
    restrict a b (table a b c qs) q q = 0 ↔ c q = 0 := by
  rw [diagonal qs hqs a b c q q ha hb, if_pos ⟨rfl,hq⟩,
    coefficient_zero_iff (a q) (b q) (c q) ha hb hc]

#print axioms weight_sum
#print axioms coefficient_bound
#print axioms coefficient_zero_iff
#print axioms sideLength
#print axioms avoidsZero
#print axioms reads_only_grid
#print axioms diagonal
#print axioms detects_zero

end GridDiagonal
