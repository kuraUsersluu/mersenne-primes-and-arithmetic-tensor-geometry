import Std

/-!
# Two independent sums with equally many reference choices

At one position a nonreference value lies in the closed integer interval
[lo,hi]. A reference choice adds beta and also increments the count, even
when beta itself lies in the interval. The counts in the two lists must
agree. Subtracting z for each reference in both sums preserves their
difference.
-/
namespace SignedOptimum

structure Entry where
  lo : Int
  hi : Int
  beta : Int

def Valid (e : Entry) : Prop :=
  e.lo ≤ e.hi ∧ max e.hi e.beta - min e.lo e.beta ≤ 1

inductive Choice : List Entry → Nat → Int → Prop where
  | nil : Choice [] 0 0
  | interval {e : Entry} {es : List Entry} {k : Nat} {a x : Int} :
      e.lo ≤ a → a ≤ e.hi → Choice es k x → Choice (e::es) k (a+x)
  | reference {e : Entry} {es : List Entry} {k : Nat} {x : Int} :
      Choice es k x → Choice (e::es) (k+1) (e.beta+x)

def upper (z : Int) : List Entry → Int
  | [] => 0
  | e::es => max e.hi (e.beta-z) + upper z es

def lower (z : Int) : List Entry → Int
  | [] => 0
  | e::es => min e.lo (e.beta-z) + lower z es

def bound (xs ys : List Entry) (z : Int) : Int := upper z ys - lower z xs

theorem choice_bounds {xs : List Entry} {k : Nat} {x : Int} (h : Choice xs k x) (z : Int) :
    lower z xs ≤ x-z*k ∧ x-z*k ≤ upper z xs := by
  induction h with
  | nil => simp [lower,upper]
  | interval hlo hhi _ ih =>
    rw [lower,upper]
    omega
  | reference _ ih =>
    rw [lower,upper,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

/-- Equal counts cancel both copies of the price z. -/
theorem weak_duality {xs ys : List Entry} {k : Nat} {x y : Int}
    (hx : Choice xs k x) (hy : Choice ys k y) (z : Int) :
    y-x ≤ bound xs ys z := by
  have hx' := (choice_bounds hx z).1
  have hy' := (choice_bounds hy z).2
  unfold bound
  omega

/- The strict count at z−1 includes the ties at z. Every count between
the two endpoints is attained by an optimum for the adjusted sum. -/
private def strict (z : Int) : List Entry → Nat
  | [] => 0
  | e::es => strict z es + if e.hi < e.beta-z then 1 else 0

private theorem strict_anti (es : List Entry) {z w : Int} (h : z ≤ w) :
    strict w es ≤ strict z es := by
  induction es with
  | nil => simp [strict]
  | cons e es ih =>
    rw [strict,strict]
    split <;> split <;> omega

private theorem strict_one (es : List Entry) (hv : ∀ e ∈ es, Valid e) :
    strict 1 es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hv e (by simp)
    unfold Valid at he
    rw [strict,ih (fun f hf => hv f (by simp [hf]))]
    split <;> omega

private theorem attain (es : List Entry) (hv : ∀ e ∈ es, Valid e) (z : Int)
    (k : Nat) (ha : strict z es ≤ k) (hb : k ≤ strict (z-1) es) :
    ∃ x : Int, Choice es k x ∧ x-z*k = upper z es := by
  induction es generalizing k with
  | nil =>
    simp [strict] at hb
    subst k
    exact ⟨0, Choice.nil, by simp [upper]⟩
  | cons e es ih =>
    have he := (hv e (by simp)).1
    have hv' (f) (hf : f ∈ es) := hv f (by simp [hf])
    rw [strict] at ha hb
    by_cases h : k ≤ strict (z-1) es ∧ e.beta-z ≤ e.hi
    · obtain ⟨x,hx,hu⟩ := ih hv' k (by split at ha <;> omega) h.1
      refine ⟨_, Choice.interval he (Int.le_refl _) hx, ?_⟩
      rw [upper]
      omega
    · have hle := strict_anti es (show z-1 ≤ z by omega)
      have hc : k ≠ 0 ∧ strict z es < k ∧ k ≤ strict (z-1) es + 1 ∧ e.hi ≤ e.beta-z := by
        split at ha <;> split at hb <;> omega
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨x,hx,hu⟩ := ih hv' k (by omega) (by omega)
        refine ⟨_, Choice.reference (e := e) hx,?_⟩
        rw [upper, Int.natCast_succ, Int.mul_add, Int.mul_one]
        omega

private def negate (e : Entry) : Entry := ⟨-e.hi,-e.lo,-e.beta⟩

private theorem valid_negate {xs : List Entry} (hx : ∀ e ∈ xs, Valid e) :
    ∀ e ∈ xs.map negate, Valid e := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have := hx f hf
  simp only [Valid,negate] at *
  omega

private theorem choice_negate {es : List Entry} {k : Nat} {x : Int}
    (h : Choice (es.map negate) k x) : Choice es k (-x) := by
  induction es generalizing k x with
  | nil =>
    cases h
    exact Choice.nil
  | cons e es ih =>
    rw [List.map_cons] at h
    cases h with
    | @interval _ _ k a x hlo hhi h =>
      simp only [negate] at hlo hhi
      rw [Int.neg_add]
      exact Choice.interval (a := -a) (by omega) (by omega) (ih h)
    | reference h =>
      rw [Int.neg_add]
      simpa only [negate,Int.neg_neg] using Choice.reference (e := e) (ih h)

private theorem upper_negate (es : List Entry) (z : Int) :
    upper (-z) (es.map negate) = -lower z es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,upper,lower,ih]
    simp only [negate]
    omega

/-- At zero, each side has an interval of optimal reference counts.
If the intervals are disjoint, a unit change of price makes the nearer
endpoint of one interval optimal for both sides. -/
private theorem price (xs ys : List Entry)
    (hx : ∀ e ∈ xs, Valid e) (hy : ∀ e ∈ ys, Valid e) :
    ∃ (z : Int) (k : Nat), -1 ≤ z ∧ z ≤ 1 ∧
      strict (-z) xs ≤ k ∧ k ≤ strict (-z-1) xs ∧
      strict z ys ≤ k ∧ k ≤ strict (z-1) ys := by
  have h1 := strict_anti xs (show (-1 : Int) ≤ 0 by decide)
  have h2 := strict_anti ys (show (-1 : Int) ≤ 0 by decide)
  by_cases h : strict (-1) xs < strict 0 ys
  · refine ⟨1,strict (-1) xs,by decide,by decide,Nat.le_refl _,?_,?_,Nat.le_of_lt h⟩
    · exact strict_anti xs (by decide)
    · rw [strict_one ys hy]
      exact Nat.zero_le _
  by_cases h' : strict (-1) ys < strict 0 xs
  · refine ⟨-1,strict (-1) ys,by decide,by decide,?_,Nat.le_of_lt h',Nat.le_refl _,?_⟩
    · change strict 1 xs ≤ _
      rw [strict_one xs hx]
      exact Nat.zero_le _
    · exact strict_anti ys (by decide)
  refine ⟨0,max (strict 0 xs) (strict 0 ys),by decide,by decide,?_⟩
  simp only [Int.neg_zero,Int.zero_sub]
  omega

theorem optimum (xs ys : List Entry)
    (hx : ∀ e ∈ xs, Valid e) (hy : ∀ e ∈ ys, Valid e) :
    ∃ (z : Int) (k : Nat) (x y : Int), -1 ≤ z ∧ z ≤ 1 ∧
      Choice xs k x ∧ Choice ys k y ∧ y-x = bound xs ys z := by
  have hneg := valid_negate hx
  obtain ⟨z,k,hlo,hhi,ha,hb,hc,hd⟩ := price (xs.map negate) ys hneg hy
  obtain ⟨x,hx',he⟩ := attain (xs.map negate) hneg (-z) k ha hb
  obtain ⟨y,hy',hf⟩ := attain ys hy z k hc hd
  refine ⟨z,k,-x,y,hlo,hhi,choice_negate hx',hy',?_⟩
  rw [upper_negate,Int.neg_mul] at he
  unfold bound
  omega

/-- The maximum is attained. The three displayed evaluations suffice,
including when either or both lists are empty. -/
theorem maximum (xs ys : List Entry)
    (hx : ∀ e ∈ xs, Valid e) (hy : ∀ e ∈ ys, Valid e) :
    ∃ (k : Nat) (x y : Int), Choice xs k x ∧ Choice ys k y ∧
      y-x = min (bound xs ys (-1)) (min (bound xs ys 0) (bound xs ys 1)) ∧
      ∀ (m : Nat) (a b : Int), Choice xs m a → Choice ys m b → b-a ≤ y-x := by
  obtain ⟨z,k,x,y,hlo,hhi,hx',hy',he⟩ := optimum xs ys hx hy
  refine ⟨k,x,y,hx',hy',?_,?_⟩
  · have hn := weak_duality hx' hy' (-1)
    have hz := weak_duality hx' hy' 0
    have hp := weak_duality hx' hy' 1
    rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl|rfl|rfl <;> omega
  · intro m a b ha hb
    rw [he]
    exact weak_duality ha hb z

#print axioms choice_bounds
#print axioms weak_duality
#print axioms optimum
#print axioms maximum

end SignedOptimum
