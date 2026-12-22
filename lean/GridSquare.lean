import Std

/-!
# Nonzero indicators from the square of a table

We use two endpoint differences and a list of pairs of integer
weights. The first part verifies the list for every order m ≥ 9,
including the four exceptional orders. The second part applies the
three maps to the centered rational table and contracts two copies
of its output. The indices label the cyclic groups. Their orders
may vary and may repeat.

The source is the section *Exact indicators from two copies* in
*Counting zeros from grids of nonzero residue classes*.
-/

namespace GridSquare

structure Vec where
  x : Int
  y : Int
  deriving DecidableEq, Repr

instance : Zero Vec := ⟨⟨0,0⟩⟩
instance : Add Vec := ⟨fun x y => ⟨x.x + y.x, x.y + y.y⟩⟩
instance : Neg Vec := ⟨fun x => ⟨-x.x,-x.y⟩⟩
instance : Sub Vec := ⟨fun x y => x + -y⟩

private theorem plus_zero (x : Vec) : x + 0 = x := by
  change (⟨x.x + 0,x.y + 0⟩ : Vec) = x
  cases x; simp

private theorem zero_plus (x : Vec) : 0 + x = x := by
  change (⟨0 + x.x,0 + x.y⟩ : Vec) = x
  cases x; simp

private theorem comm (x y : Vec) : x + y = y + x := by
  change (⟨x.x + y.x,x.y + y.y⟩ : Vec) = ⟨y.x + x.x,y.y + x.y⟩
  simp only [Vec.mk.injEq]; omega

private theorem minus_zero (x : Vec) : x - 0 = x := by
  exact plus_zero x

private theorem zero_minus (x : Vec) : 0 - x = -x := by
  change (⟨0 + -x.x, 0 + -x.y⟩ : Vec) = ⟨-x.x,-x.y⟩
  simp

private theorem assoc (x y z : Vec) : x + y + z = x + (y + z) := by
  change (⟨x.x + y.x + z.x,x.y + y.y + z.y⟩ : Vec) =
    ⟨x.x + (y.x + z.x),x.y + (y.y + z.y)⟩
  simp [Int.add_assoc]

private theorem interchange (x y z t : Vec) : (x+y)+(z+t) = (x+z)+(y+t) := by
  change (⟨(x.x + y.x) + (z.x + t.x),(x.y + y.y) + (z.y + t.y)⟩ : Vec) =
    ⟨(x.x + z.x) + (y.x + t.x),(x.y + z.y) + (y.y + t.y)⟩
  simp only [Vec.mk.injEq]; omega

private theorem neg_sum (x y : Vec) : -x - y = -(x+y) := by
  change (⟨-x.x + -y.x,-x.y + -y.y⟩ : Vec) = ⟨-(x.x + y.x),-(x.y + y.y)⟩
  simp only [Vec.mk.injEq]; omega

def u : Vec := ⟨1,0⟩
def v : Vec := ⟨0,1⟩
def w : Vec := ⟨-1,-1⟩

def UnitPair (x : Vec) : Prop :=
  x = u ∨ x = v ∨ x = w ∨ x = -u ∨ x = -v ∨ x = -w

instance (x : Vec) : Decidable (UnitPair x) := by unfold UnitPair; infer_instance

def quadratic (x : Vec) := x.x * x.x - x.x * x.y + x.y * x.y

theorem unit_norm {x : Vec} (hx : UnitPair x) : quadratic x = 1 := by
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem unit_neg {x : Vec} (hx : UnitPair x) : UnitPair (-x) := by
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def left (x : Vec) : Vec := ⟨x.y,x.y-x.x⟩
def right (x : Vec) : Vec := ⟨x.x-x.y,x.x⟩

private theorem unit_split {x : Vec} (hx : UnitPair x) :
    UnitPair (left x) ∧ UnitPair (right x) := by
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem split_sum (x : Vec) : left x + right x = x := by
  change (⟨x.y + (x.x-x.y),(x.y-x.x) + x.x⟩ : Vec) = x
  cases x
  simp only [Vec.mk.injEq]; omega

/-- Weights are indexed starting at 1. -/
def total : Nat → (Nat → Vec) → Vec
  | 0, _ => 0
  | n+1, f => total n f + f (n+1)

private theorem total_add (n : Nat) (f g : Nat → Vec) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, total, ih, interchange]

private theorem total_append (m n : Nat) (f : Nat → Vec) :
    total (m+n) f = total m f + total n (fun i => f (m+i)) := by
  induction n with
  | zero => rw [Nat.add_zero, total, plus_zero]
  | succ n ih =>
    rw [Nat.add_succ, total, ih, assoc]
    rfl

private theorem total_congr (n : Nat) {f g : Nat → Vec}
    (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi h' => h i hi (by omega)), h (n+1) (by omega) (by omega)]

private theorem padded (m n : Nat) (hmn : m ≤ n) (f : Nat → Vec) :
    total n (fun i => if i ≤ m then f i else 0) = total m f := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m; rfl
  | succ n ih =>
    by_cases h : m = n+1
    · subst m
      exact total_congr _ fun i _ hi => if_pos hi
    · rw [total, ih (by omega), if_neg (by omega), plus_zero]

/-- Use opposite pairs, starting with u,v,w if the length is odd. -/
def base (r i : Nat) : Vec :=
  if r%2 = 1 ∧ i ≤ 3 then
    if i = 1 then u else if i = 2 then v else w
  else if i%2 = 1 then u else -u

private theorem base_unit (r i : Nat) : UnitPair (base r i) := by
  unfold base
  split
  · split
    · decide
    · split <;> decide
  · split <;> decide

private theorem base_sum (r : Nat) (hr : 2 ≤ r) : total r (base r) = 0 := by
  match r with
  | 0 | 1 => omega
  | 2 | 3 => decide
  | n+4 =>
    have he : base (n+4) = base (n+2) := by
      funext i
      unfold base
      rw [show (n+4)%2 = (n+2)%2 by omega]
    rw [total, total, he, base_sum (n+2) (by omega)]
    unfold base
    split <;> first | omega | skip
    split <;> split <;> first | omega | skip
    all_goals split <;> first | omega | decide
termination_by r

/-- The original list has length r. Split its first d entries into pairs. -/
def splitList (r d i : Nat) : Vec :=
  if i ≤ d then left (base r i)
  else if i ≤ r then base r i else right (base r (i-r))

private theorem split_unit (r d i : Nat) : UnitPair (splitList r d i) := by
  unfold splitList
  split
  · exact (unit_split (base_unit r i)).1
  · split
    · exact base_unit r i
    · exact (unit_split (base_unit r (i-r))).2

private theorem split_total (r d : Nat) (hr : 2 ≤ r) (hd : d ≤ r) :
    total (r+d) (splitList r d) = 0 := by
  rw [total_append]
  let g := fun i => right (base r i)
  have last : total d (fun i => splitList r d (r+i)) = total d g := by
    apply total_congr
    intro i hi _
    simp [splitList, g, show ¬r+i ≤ d by omega, show ¬r+i ≤ r by omega]
  rw [last, ← padded d r hd g, ← total_add]
  refine Eq.trans ?_ (base_sum r hr)
  apply total_congr
  intro i _ hi
  by_cases h : i ≤ d
  · simp [splitList, h, g, split_sum]
  · simp [splitList, h, hi, plus_zero]

structure Plan where
  a : Nat
  b : Nat
  h : Nat
  s : Nat → Vec

/-- The coefficient of the last list at index t, extended by zero. -/
def term (p : Plan) (t : Nat) := if 1 ≤ t ∧ t ≤ p.h then p.s t else 0

/-- Coefficient of z^t after multiplication by (1-z^a)(1-z^b). -/
def coefficient (p : Plan) (t : Nat) :=
  term p t - term p (t-p.a) - term p (t-p.b) + term p (t-(p.a+p.b))

/-- All the local conditions needed for a group of order m. -/
def Valid (m : Nat) (p : Plan) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.h ∧ p.a+p.b+p.h+1 = m ∧
  total p.h p.s = 0 ∧ ∀ t : Fin m, 0 < t.val → UnitPair (coefficient p t.val)

def regular (r d : Nat) : Plan := ⟨r+d,2*r+d,r+d,splitList r d⟩

private theorem regular_unit (r d t : Nat) (hr : 2 ≤ r) (hd : d ≤ r)
    (ht : 1 ≤ t) (ht' : t ≤ 4*r+3*d) : UnitPair (coefficient (regular r d) t) := by
  let a := r+d
  let b := 2*r+d
  let p := regular r d
  have h0 (i : Nat) (h : i = 0 ∨ a < i) : term p i = 0 := by
    have hp : p.h = a := rfl
    rw [term, hp, if_neg (by omega)]
  have h1 (i : Nat) (h : 1 ≤ i ∧ i ≤ a) : term p i = splitList r d i := by
    have hp : p.h = a := rfl
    rw [term, hp, if_pos h]
    rfl
  have hab : a ≤ b ∧ b ≤ 2*a ∧ a+b = 3*r+2*d ∧ b = a+r ∧ a = r+d := by
    unfold a b; omega
  change UnitPair (term p t - term p (t-a) - term p (t-b) + term p (t-(a+b)))
  by_cases ha : t ≤ a
  · rw [h1 t (by omega), h0 (t-a) (by omega), h0 (t-b) (by omega),
        h0 (t-(a+b)) (by omega), minus_zero, minus_zero, plus_zero]
    exact split_unit r d t
  by_cases hb : t ≤ b
  · rw [h0 t (by omega), h1 (t-a) (by omega), h0 (t-b) (by omega),
        h0 (t-(a+b)) (by omega), zero_minus, minus_zero, plus_zero]
    exact unit_neg (split_unit r d _)
  by_cases ho : t ≤ 2*a
  · rw [h0 t (by omega), h1 (t-a) (by omega), h1 (t-b) (by omega),
        h0 (t-(a+b)) (by omega), zero_minus, plus_zero, neg_sum, comm]
    have he : splitList r d (t-a) = right (base r (t-b)) := by
      rw [splitList, if_neg (by omega), if_neg (by omega), show t-a-r = t-b by omega]
    rw [he, splitList, if_pos (by omega), split_sum]
    exact unit_neg (base_unit r _)
  by_cases hab' : t ≤ a+b
  · rw [h0 t (by omega), h0 (t-a) (by omega), h1 (t-b) (by omega),
        h0 (t-(a+b)) (by omega), minus_zero, zero_minus, plus_zero]
    exact unit_neg (split_unit r d _)
  · rw [h0 t (by omega), h0 (t-a) (by omega), h0 (t-b) (by omega),
        h1 (t-(a+b)) (by omega), minus_zero, minus_zero, zero_plus]
    exact split_unit r d _

private theorem regular_valid (m r d : Nat) (hr : 2 ≤ r) (hd : d ≤ r)
    (hm : m = 4*r+3*d+1) : Valid m (regular r d) := by
  refine ⟨by show 0 < r+d; omega, by show 0 < 2*r+d; omega,
    by show 0 < r+d; omega, by show r+d+(2*r+d)+(r+d)+1 = m; omega, split_total r d hr hd, ?_⟩
  intro t ht
  have := t.isLt
  exact regular_unit r d t.val hr hd ht (by omega)

def fromList (a b : Nat) (s : List Vec) : Plan :=
  ⟨a,b,s.length,fun i => s[i-1]?.getD 0⟩

/-- The four short lists are the exceptions in the table in the proof. -/
def plan (m : Nat) : Plan :=
  if m = 10 then fromList 2 3 [u,-u,-v,v]
  else if m = 11 then fromList 3 4 [u,v,w]
  else if m = 14 then fromList 2 3 [u,-u,0,-v,0,-u,u,v]
  else if m = 18 then fromList 3 8 [u,v,-u,-v,-w,w]
  else
    let h := (m+2)/4
    let d := 4*h-(m-1)
    regular (h-d) d

theorem plan_valid (m : Nat) (hm : 9 ≤ m) : Valid m (plan m) := by
  unfold plan
  split
  · subst m; unfold Valid; decide
  split
  · subst m; unfold Valid; decide
  split
  · subst m; unfold Valid; decide
  split
  · subst m; unfold Valid; decide
  · apply regular_valid <;> omega

theorem avoidsZero (m : Nat) (hm : 9 ≤ m) (x y z : Nat)
    (hx : x ≤ (plan m).a) (hy : y ≤ (plan m).b) (hz : 1 ≤ z) (hz' : z ≤ (plan m).h) :
    1 ≤ x+y+z ∧ x+y+z < m := by
  have := (plan_valid m hm).2.2.2.1
  omega

/-- The local identity holds at zero and at all nonzero representatives. -/
theorem coefficient_norm (m t : Nat) (hm : 9 ≤ m) (ht : t < m) :
    quadratic (coefficient (plan m) t) = if t = 0 then 0 else 1 := by
  by_cases h : t = 0
  · subst t
    have he : coefficient (plan m) 0 = 0 := by
      simp [coefficient, term, minus_zero, plus_zero]
    rw [he, if_pos rfl]
    rfl
  · rw [if_neg h]
    exact unit_norm ((plan_valid m hm).2.2.2.2.2 ⟨t,ht⟩ (by show 0 < t; omega))

/-- Either scalar component, embedded in the rationals. -/
def component (side : Bool) (x : Vec) : Rat := if side then x.y else x.x

private theorem component_zero (side : Bool) : component side 0 = 0 := by
  cases side <;> rfl

private theorem component_add (side : Bool) (x y : Vec) :
    component side (x+y) = component side x + component side y := by
  cases side
  · exact Rat.intCast_add x.x y.x
  · exact Rat.intCast_add x.y y.y

private theorem component_sub (side : Bool) (x y : Vec) :
    component side (x-y) = component side x - component side y := by
  cases side
  · exact Rat.intCast_sub x.x y.x
  · exact Rat.intCast_sub x.y y.y

private theorem component_norm (x : Vec) :
    component false x * component false x - component false x * component true x +
      component true x * component true x = (quadratic x : Rat) := by
  simp [component, quadratic, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub]

/-- Sum with the scalar weights of one component from positions 1 through n. -/
def combine : Nat → (Nat → Vec) → Bool → (Nat → Rat) → Rat
  | 0, _, _, _ => 0
  | n+1, f, side, g => combine n f side g + component side (f (n+1)) * g (n+1)

private theorem combine_const (n : Nat) (f : Nat → Vec) (side : Bool) (c : Rat) :
    combine n f side (fun _ => c) = component side (total n f) * c := by
  induction n with
  | zero => simp only [combine, total, component_zero, Rat.zero_mul]
  | succ n ih => rw [combine, total, ih, component_add, Rat.add_mul]

private theorem combine_add (n : Nat) (f : Nat → Vec) (side : Bool) (g h : Nat → Rat) :
    combine n f side (fun j => g j + h j) = combine n f side g + combine n f side h := by
  induction n with
  | zero => simp only [combine, Rat.zero_add]
  | succ n ih => rw [combine, combine, combine, ih]; grind

private theorem combine_sub (n : Nat) (f : Nat → Vec) (side : Bool) (g h : Nat → Rat) :
    combine n f side (fun j => g j - h j) = combine n f side g - combine n f side h := by
  induction n with
  | zero => simp only [combine, Rat.sub_self]
  | succ n ih => rw [combine, combine, combine, ih]; grind

private theorem combine_hit (n : Nat) (f : Nat → Vec) (side : Bool) (i t : Nat) :
    combine n f side (fun j => if i+j=t then 1 else 0) =
      if 1 ≤ t-i ∧ t-i ≤ n then component side (f (t-i)) else 0 := by
  induction n with
  | zero => rw [combine, if_neg (by omega)]
  | succ n ih =>
    rw [combine, ih]
    by_cases h : i+(n+1) = t
    · rw [if_pos h, if_neg (by omega), if_pos (by omega),
          show t-i = n+1 by omega, Rat.mul_one, Rat.zero_add]
    · rw [if_neg h, Rat.mul_zero, Rat.add_zero]
      split <;> split <;> first | rfl | omega

private theorem matched_term (p : Plan) (side : Bool) (i t : Nat) :
    combine p.h p.s side (fun j => if i+j=t then 1 else 0) = component side (term p (t-i)) := by
  rw [combine_hit, term]
  split <;> simp [component_zero]

/-- The first two linear maps are endpoint differences. -/
def mixed (a b : Nat) (T : Nat → Nat → Nat → Rat) (z : Nat) : Rat :=
  (T 0 0 z - T a 0 z) - (T 0 b z - T a b z)

def project (p q r : Plan) (side : Bool) (T : Nat → Nat → Nat → Rat) : Rat :=
  combine r.h r.s side (mixed p.a q.b T)

private theorem project_add (p q r : Plan) (side : Bool) (T T' : Nat → Nat → Nat → Rat) :
    project p q r side (fun x y z => T x y z + T' x y z) =
      project p q r side T + project p q r side T' := by
  unfold project
  rw [← combine_add]
  apply congrArg (combine r.h r.s side)
  funext z
  unfold mixed
  grind

private theorem project_const (p q r : Plan) (side : Bool) (c : Rat) :
    project p q r side (fun _ _ _ => c) = 0 := by
  unfold project mixed
  simp only [Rat.sub_self, combine_const, Rat.mul_zero]

/-- The exact centered contribution at one cyclic group. -/
def response (m t x y z : Nat) : Rat :=
  (if x+y+z=t then 1 else 0) - 1 / (m:Rat)

theorem local_entry (p : Plan) (m t : Nat) (side : Bool) :
    project p p p side (response m t) = component side (coefficient p t) := by
  have eq : mixed p.a p.b (response m t) = fun z =>
      ((if 0+z=t then (1:Rat) else 0) - (if p.a+z=t then 1 else 0)) -
      ((if p.b+z=t then 1 else 0) - (if p.a+p.b+z=t then 1 else 0)) := by
    funext z
    simp only [mixed, response, Nat.add_zero, Nat.zero_add]
    grind
  rw [project, eq]
  simp only [combine_sub, matched_term, coefficient, component_sub, component_add, Nat.sub_zero]
  grind

variable {ι : Type} [DecidableEq ι]

/-- A point on a side changes one coordinate from its base value.
The base values on the three sides are 0,0,1. -/
def contribution (m c : ι → Nat) (i q r s : ι) (x y z : Nat) : Rat :=
  response (m i) (c i) (if i=q then x else 0) (if i=r then y else 0)
    (if i=s then z else 1)

/-- Values of the table on the three lines indexed by q,r,s. Each
entry sums over the entire list of groups. -/
def table (m c : ι → Nat) (q r s : ι) : List ι → Nat → Nat → Nat → Rat
  | [], _, _, _ => 0
  | i::is, x, y, z => contribution m c i q r s x y z + table m c q r s is x y z

theorem all_queries (m : ι → Nat) (hm : ∀ i, 9 ≤ m i) (i q r s : ι) (x y z : Nat)
    (hx : x ≤ (plan (m q)).a) (hy : y ≤ (plan (m r)).b)
    (hz : 1 ≤ z) (hz' : z ≤ (plan (m s)).h) :
    let sum := (if i=q then x else 0) + (if i=r then y else 0) + (if i=s then z else 1)
    1 ≤ sum ∧ sum < m i := by
  apply avoidsZero (m i) (hm i)
  · split
    · subst q; exact hx
    · omega
  · split
    · subst r; exact hy
    · omega
  · split <;> omega
  · split
    · subst s; exact hz'
    · exact (plan_valid (m i) (hm i)).2.2.1

private theorem image_one (m c : ι → Nat) (i q r s : ι) (side : Bool) (hs : 9 ≤ m s) :
    project (plan (m q)) (plan (m r)) (plan (m s)) side (contribution m c i q r s) =
      if i=q ∧ i=r ∧ i=s then component side (coefficient (plan (m q)) (c q)) else 0 := by
  by_cases hi : i = q
  · subst i
    by_cases hj : q = r
    · subst r
      by_cases hk : q = s
      · subst s
        have he : contribution m c q q q q = response (m q) (c q) := by
          funext x y z; simp [contribution]
        rw [he, if_pos ⟨rfl,rfl,rfl⟩]
        exact local_entry _ _ _ _
      · have h0 := (plan_valid (m s) hs).2.2.2.2.1
        unfold project mixed
        simp [contribution, hk, combine_const, h0, component_zero, Rat.zero_mul]
    · unfold project mixed
      simp [contribution, hj, Rat.sub_self, combine_const, Rat.mul_zero]
  · unfold project mixed
    simp [contribution, hi, Rat.sub_self, combine_const, Rat.mul_zero]

def paired (m c : ι → Nat) (is : List ι) (q r s : ι) (side : Bool) : Rat :=
  project (plan (m q)) (plan (m r)) (plan (m s)) side (table m c q r s is)

/-- A single copy has two components at each diagonal index. -/
theorem pair_restriction (m c : ι → Nat) (hm : ∀ i, 9 ≤ m i)
    (is : List ι) (h : is.Nodup) (q r s : ι) (side : Bool) :
    paired m c is q r s side =
      if q=r ∧ q=s ∧ q ∈ is then component side (coefficient (plan (m q)) (c q)) else 0 := by
  induction is with
  | nil => simp [paired, table, project_const]
  | cons i is ih =>
    rw [List.nodup_cons] at h
    have he : paired m c (i::is) q r s side =
        project (plan (m q)) (plan (m r)) (plan (m s)) side (contribution m c i q r s) +
        paired m c is q r s side := by
      simp only [paired, table, project_add]
    rw [he, image_one m c i q r s side (hm s), ih h.2]
    simp only [List.mem_cons]
    grind

/-- Contract copies with the same index on each side. The quadratic
form is the value of the last bilinear contraction on two equal vectors. -/
def squareEntry (m c : ι → Nat) (is : List ι) (q r s : ι) : Rat :=
  let x := paired m c is q r s false
  let y := paired m c is q r s true
  x*x - x*y + y*y

theorem square_restriction (m c : ι → Nat) (hm : ∀ i, 9 ≤ m i) (hc : ∀ i, c i < m i)
    (is : List ι) (h : is.Nodup) (q r s : ι) (hq : q ∈ is) :
    squareEntry m c is q r s = if q=r ∧ q=s ∧ c q ≠ 0 then 1 else 0 := by
  simp only [squareEntry, pair_restriction m c hm is h, hq, and_true]
  by_cases he : q=r ∧ q=s
  · rw [if_pos he, if_pos he, component_norm, coefficient_norm (m q) (c q) (hm q) (hc q)]
    by_cases hz : c q = 0
    · rw [if_pos hz, Rat.intCast_zero, if_neg (by grind)]
    · rw [if_neg hz, Rat.intCast_one, if_pos ⟨he.1,he.2,hz⟩]
  · rw [if_neg he, if_neg he, if_neg (by grind)]
    grind

#print axioms unit_norm
#print axioms plan_valid
#print axioms avoidsZero
#print axioms coefficient_norm
#print axioms local_entry
#print axioms all_queries
#print axioms pair_restriction
#print axioms square_restriction

end GridSquare
