import Std

/-!
# The degree obstruction from disjoint pairs and singletons

This module proves the lower-bound argument of the single-block degree
theorem in *Counting zeros from grids of nonzero residue
classes*, once the disjoint pairs and singletons have been selected.
A position in the list represents one pair or one singleton. Its
left coordinate belongs to the block. Its right coordinate may be
outside the block, or absent. The numbers L and R count nonzero
classes, so R = 0 represents a singleton.

The test family allows both targets zero or exactly one nonzero
target in a position. The nonzero target ranges over all its nonzero
classes. Remaining coordinates of the original problem are fixed.
Their matches and all centering constants contribute an arbitrary
constant to each response. The proof works on this restricted family
because any polynomial valid on all targets agrees here as well.
-/

namespace GridDegree

structure Position where
  L : Nat
  R : Nat
  rightInBlock : Bool

inductive State
  | zero
  | left (t : Nat)
  | right (t : Nat)

def allowed (p : Position) : State → Prop
  | .zero => True
  | .left t => t < p.L
  | .right t => t < p.R

def valid : List Position → List State → Prop
  | [], [] => True
  | p::ps, x::xs => allowed p x ∧ valid ps xs
  | _, _ => False

/-- The query picks one nonzero class on each present coordinate.
The classes are numbered from 0. The separate state zero represents
no nonzero target in this position. -/
def atom (i j : Nat) : State → Rat
  | .zero => 0
  | .left t => if i = t then 1 else 0
  | .right t => if j = t then 1 else 0

inductive Query : List Position → (List State → Rat) → Prop
  | base (c : Rat) : Query [] (fun _ => c)
  | extend {p ps i j f} (hi : i < p.L) (hj : p.R = 0 ∨ j < p.R) (hf : Query ps f) :
      Query (p::ps) (fun xs => atom i j (xs.headD .zero) + f xs.tail)

/-- Sums of scalar multiples of products of at most d queries.
The same query can occur several times. -/
inductive Degree (ps : List Position) : Nat → (List State → Rat) → Prop
  | const {d} (c : Rat) : Degree ps d (fun _ => c)
  | add {d f g} : Degree ps d f → Degree ps d g → Degree ps d (fun x => f x + g x)
  | step {d f g} : Query ps g → Degree ps d f → Degree ps (d+1) (fun x => g x * f x)

private inductive LocalDegree (p : Position) : Nat → (State → Rat) → Prop
  | const {d} (c : Rat) : LocalDegree p d (fun _ => c)
  | step {d f i j} (hi : i < p.L) (hj : p.R = 0 ∨ j < p.R) :
      LocalDegree p d f → LocalDegree p (d+1) (fun x => atom i j x * f x)

def cost (p : Position) := if p.R = 0 then 1 else 2

def totalCost : List Position → Nat
  | [] => 0
  | p::ps => cost p + totalCost ps

/-- Count of pairs, with singletons omitted. -/
def pairs : List Position → Nat
  | [] => 0
  | p::ps => (if p.R = 0 then 0 else 1) + pairs ps

theorem cost_formula (ps : List Position) : totalCost ps = ps.length + pairs ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [totalCost, cost, ih, pairs, List.length_cons]
    split <;> omega

private def sumTo : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

private theorem sumTo_add (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo, Rat.add_zero]
  | succ n ih => rw [sumTo, sumTo, sumTo, ih]; grind

private theorem sumTo_const (n : Nat) (a : Rat) :
    sumTo n (fun _ => a) = (n:Rat)*a := by
  induction n with
  | zero => exact (Rat.zero_mul a).symm
  | succ n ih =>
    rw [sumTo, ih, Rat.natCast_add]
    change (n:Rat) * a + a = ((n:Rat) + 1) * a
    grind

private theorem sumTo_scale (n : Nat) (a : Rat) (f : Nat → Rat) :
    sumTo n (fun i => a * f i) = a * sumTo n f := by
  induction n with
  | zero => simp [sumTo, Rat.mul_zero]
  | succ n ih => rw [sumTo, sumTo, ih, Rat.mul_add]

private theorem sumTo_congr (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumTo_hit (n j : Nat) :
    sumTo n (fun i => if j = i then 1 else 0) = if j < n then 1 else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, ih]
    split <;> split <;> split <;> first | omega | grind

/-- The left and right averages in a pair are multiplied by their
respective numbers of nonzero classes. At a singleton we use the
unnormalized left difference. -/
def testOne (p : Position) (f : State → Rat) : Rat :=
  sumTo p.L (fun i => f (.left i)) - (p.L:Rat) * f .zero -
    (sumTo p.R (fun i => f (.right i)) - (p.R:Rat) * f .zero)

private theorem testOne_congr (p : Position) {f g : State → Rat}
    (h : ∀ x, allowed p x → f x = g x) : testOne p f = testOne p g := by
  have he : f .zero = g .zero := h .zero trivial
  have hl := sumTo_congr p.L (f := fun i => f (.left i)) (g := fun i => g (.left i))
    (fun i hi => h (.left i) hi)
  have hr := sumTo_congr p.R (f := fun i => f (.right i)) (g := fun i => g (.right i))
    (fun i hi => h (.right i) hi)
  rw [testOne, testOne, he, hl, hr]

private theorem testOne_const (p : Position) (a : Rat) : testOne p (fun _ => a) = 0 := by
  simp only [testOne, sumTo_const, Rat.sub_self]

private theorem testOne_add (p : Position) (f g : State → Rat) :
    testOne p (fun x => f x + g x) = testOne p f + testOne p g := by
  simp only [testOne, sumTo_add]
  grind

private theorem testOne_scale (p : Position) (a : Rat) (f : State → Rat) :
    testOne p (fun x => a * f x) = a * testOne p f := by
  simp only [testOne, sumTo_scale]
  grind

private theorem testOne_mul (p : Position) (a : Rat) (f : State → Rat) :
    testOne p (fun x => f x * a) = testOne p f * a := by
  simp only [Rat.mul_comm _ a, testOne_scale]

/-- The two nonzero target choices cancel on every legal local query. -/
theorem pair_kills_query (p : Position) (i j : Nat) (hi : i < p.L) (hj : j < p.R) :
    testOne p (atom i j) = 0 := by
  simp only [testOne, atom, sumTo_hit, if_pos hi, if_pos hj, Rat.mul_zero]
  grind

private theorem testOne_kills {p : Position} {d : Nat} {f : State → Rat}
    (h : LocalDegree p d f) (hd : d < cost p) : testOne p f = 0 := by
  cases h with
  | const a => exact testOne_const p a
  | @step d f i j hi hj h =>
    unfold cost at hd
    have hR : j < p.R := by split at hd <;> omega
    cases h with
    | const a => rw [testOne_mul, pair_kills_query p i j hi hR, Rat.zero_mul]
    | step _ _ _ => split at hd <;> omega

/-- Product of the disjoint tests, acting only on valid states. -/
def test : List Position → (List State → Rat) → Rat
  | [], f => f []
  | p::ps, f => testOne p fun x => test ps (fun xs => f (x::xs))

theorem test_congr (ps : List Position) {f g : List State → Rat}
    (h : ∀ xs, valid ps xs → f xs = g xs) : test ps f = test ps g := by
  induction ps generalizing f g with
  | nil => exact h [] trivial
  | cons p ps ih =>
    rw [test, test]
    apply testOne_congr
    intro x hx
    exact ih fun xs hxs => h (x::xs) ⟨hx,hxs⟩

private theorem test_add (ps : List Position) (f g : List State → Rat) :
    test ps (fun xs => f xs + g xs) = test ps f + test ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [test, ih, testOne_add]

private theorem test_scale (ps : List Position) (a : Rat) (f : List State → Rat) :
    test ps (fun xs => a * f xs) = a * test ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [test, ih, testOne_scale]

private theorem test_separated (p : Position) (ps : List Position) (a : Rat)
    (g : State → Rat) (h : List State → Rat) :
    test (p::ps) (fun xs => g (xs.headD .zero) * a * h xs.tail) =
      testOne p g * a * test ps h := by
  simp only [test, List.headD_cons, List.tail_cons, test_scale, testOne_mul]

/-- In each expanded monomial, a query contributes to the first
position or to the rest. Track the degrees already sent to each part. -/
private theorem extend_test {p : Position} {ps : List Position}
    (tail : ∀ {d : Nat} {f : List State → Rat}, Degree ps d f → d < totalCost ps → test ps f = 0)
    {d : Nat} {f : List State → Rat} (hf : Degree (p::ps) d f)
    {k e : Nat} {g : State → Rat} {h : List State → Rat}
    (hg : LocalDegree p k g) (hh : Degree ps e h) (hd : d+k+e < cost p + totalCost ps) :
    test (p::ps) (fun xs => g (xs.headD .zero) * f xs * h xs.tail) = 0 := by
  induction hf generalizing k e g h with
  | const a =>
    rw [test_separated]
    by_cases hk : k < cost p
    · rw [testOne_kills hg hk, Rat.zero_mul, Rat.zero_mul]
    · rw [tail hh (by omega), Rat.mul_zero]
  | @add d f₁ f₂ _ _ ih jh =>
    have he :
        (fun xs : List State => g (xs.headD .zero) * (f₁ xs + f₂ xs) * h xs.tail) =
        (fun xs => g (xs.headD .zero) * f₁ xs * h xs.tail +
                   g (xs.headD .zero) * f₂ xs * h xs.tail) := by
      funext xs; grind
    rw [he, test_add, ih hg hh hd, jh hg hh hd, Rat.add_zero]
  | @step d f x hx _ ih =>
    cases hx with
    | @extend _ _ i j y hi hj hy =>
      have he :
          (fun xs : List State => g (xs.headD .zero) *
            ((atom i j (xs.headD .zero) + y xs.tail) * f xs) * h xs.tail) =
          (fun xs => (atom i j (xs.headD .zero) * g (xs.headD .zero)) * f xs * h xs.tail +
                    g (xs.headD .zero) * f xs * (y xs.tail * h xs.tail)) := by
        funext xs; grind
      rw [he, test_add]
      have h₁ := ih (LocalDegree.step hi hj hg) hh (by omega)
      have h₂ := ih hg (Degree.step hy hh) (by omega)
      have add_zero {a b : Rat} (ha : a = 0) (hb : b = 0) : a+b = 0 := by
        rw [ha, hb, Rat.add_zero]
      exact add_zero h₁ h₂

/-- Each pair costs two factors and each singleton costs one factor. -/
theorem kills_lower_degree (ps : List Position) {d : Nat} {f : List State → Rat}
    (hf : Degree ps d f) (hd : d < totalCost ps) : test ps f = 0 := by
  induction ps generalizing d f with
  | nil => simp [totalCost] at hd
  | cons p ps ih =>
    rw [totalCost] at hd
    have h := extend_test (p := p) (ps := ps) (fun h h' => ih h h') hf
      (LocalDegree.const (d := 0) 1) (Degree.const (d := 0) 1) (by omega)
    simpa only [Rat.one_mul, Rat.mul_one] using h

/-- A left target is in the chosen block. A right target is counted
only when the two members of that pair are in the same block. -/
def contribution (p : Position) : State → Nat
  | .zero => 0
  | .left _ => 1
  | .right _ => if p.rightInBlock then 1 else 0

def nonzeroCount : List Position → List State → Nat
  | p::ps, x::xs => contribution p x + nonzeroCount ps xs
  | _, _ => 0

def factor (p : Position) : Rat :=
  (p.L : Rat) - ((if p.rightInBlock then p.R else 0 : Nat) : Rat)

def factors : List Position → Rat
  | [] => 1
  | p::ps => factor p * factors ps

/-- Forward differences in the number of nonzero coordinates. The
zero count decreases by one at each step. -/
def difference : Nat → (Nat → Rat) → Nat → Rat
  | 0, F, t => F t
  | n+1, F, t => difference n F (t+1) - difference n F t

private theorem testOne_count (p : Position) (F : Nat → Rat) (t : Nat) :
    testOne p (fun x => F (t + contribution p x)) = factor p * (F (t+1) - F t) := by
  cases h : p.rightInBlock <;>
    simp only [testOne, contribution, h, Bool.false_eq_true, if_false, if_true,
      Nat.add_zero, sumTo_const, factor]
  · change _ = ((p.L:Rat) - 0) * _
    grind
  · grind

/-- The value of the mixed test on a function of the count. -/
theorem test_count (ps : List Position) (F : Nat → Rat) (t : Nat) :
    test ps (fun xs => F (t + nonzeroCount ps xs)) =
      factors ps * difference ps.length F t := by
  induction ps generalizing t with
  | nil => simp [test, factors, difference, nonzeroCount, Rat.one_mul]
  | cons p ps ih =>
    rw [test, factors, List.length_cons, difference]
    simp only [nonzeroCount, ← Nat.add_assoc, ih, testOne_scale]
    rw [testOne_count p (difference ps.length F) t]
    grind

/-- For two members in the block this requires unequal orders.
For a singleton or an outside partner it requires a nonempty left alphabet. -/
def separated (p : Position) := p.L ≠ (if p.rightInBlock then p.R else 0)

theorem factors_nonzero (ps : List Position) (hs : ∀ p ∈ ps, separated p) :
    factors ps ≠ 0 := by
  induction ps with
  | nil => exact (by decide : (1:Rat) ≠ 0)
  | cons p ps ih =>
    have he := hs p (by simp)
    have hp : factor p ≠ 0 := by
      intro hz
      apply he
      apply Rat.natCast_inj.mp
      unfold factor at hz
      grind
    rw [factors, Ne, Rat.mul_eq_zero]
    exact fun h => h.elim hp (ih (fun q hq => hs q (by simp [hq])))

/-- Let F(t) be the desired output when t of the selected coordinates
in the block have nonzero targets. A nonzero highest difference forces
degree at least the number of positions plus the number of pairs. -/
theorem lower_bound (ps : List Position) (hs : ∀ p ∈ ps, separated p)
    (F : Nat → Rat) (hdiff : difference ps.length F 0 ≠ 0)
    {d : Nat} {f : List State → Rat} (hf : Degree ps d f)
    (hagrees : ∀ xs, valid ps xs → f xs = F (nonzeroCount ps xs)) :
    ps.length + pairs ps ≤ d := by
  rw [← cost_formula]
  by_cases hd : d < totalCost ps
  · have h₀ := kills_lower_degree ps hf hd
    have hc := test_count ps F 0
    simp only [Nat.zero_add] at hc
    rw [test_congr ps hagrees, hc, Rat.mul_eq_zero] at h₀
    exact False.elim (h₀.elim (factors_nonzero ps hs) hdiff)
  · omega

private theorem difference_constant (n : Nat) (F : Nat → Rat) (t : Nat) (a : Rat)
    (h : ∀ i, t ≤ i → i ≤ t+n+1 → F i = a) :
    difference (n+1) F t = 0 := by
  induction n generalizing t with
  | zero =>
    rw [difference, difference, difference, h (t+1) (by omega) (by omega),
      h t (by omega) (by omega), Rat.sub_self]
  | succ n ih =>
    rw [difference, ih (t+1) (fun i hi hi' => h i (by omega) (by omega)),
        ih t (fun i hi hi' => h i hi (by omega)), Rat.sub_self]

def threshold (k i : Nat) : Rat := if i ≤ k then 1 else 0

/-- Consecutive differences across a threshold have alternating signs.
At a boundary one of the two previous differences is zero. -/
private theorem threshold_sign (n k t : Nat) (ht : t ≤ k) (hk : k < t+n+1) :
    if (n+1+k+t)%2 = 0 then 0 < difference (n+1) (threshold k) t
    else difference (n+1) (threshold k) t < 0 := by
  induction n generalizing t with
  | zero =>
    rw [if_neg (by omega), difference, difference, difference,
        threshold, threshold, if_neg (by omega), if_pos ht]
    grind
  | succ n ih =>
    have left : (t = k ∧ difference (n+1) (threshold k) (t+1) = 0) ∨
        (t < k ∧ (if (n+1+k+(t+1))%2 = 0 then 0 < difference (n+1) (threshold k) (t+1)
          else difference (n+1) (threshold k) (t+1) < 0)) := by
      by_cases h : t = k
      · refine Or.inl ⟨h,difference_constant n _ _ 0 ?_⟩
        intro i hi _
        exact if_neg (by omega : ¬i ≤ k)
      · exact Or.inr ⟨by omega,ih (t+1) (by omega) (by omega)⟩
    have right : (t+n+1 ≤ k ∧ difference (n+1) (threshold k) t = 0) ∨
        (k < t+n+1 ∧ (if (n+1+k+t)%2 = 0 then 0 < difference (n+1) (threshold k) t
          else difference (n+1) (threshold k) t < 0)) := by
      by_cases h : t+n+1 ≤ k
      · refine Or.inl ⟨h,difference_constant n _ _ 1 ?_⟩
        intro i _ hi
        exact if_pos (by omega : i ≤ k)
      · exact Or.inr ⟨by omega,ih t ht (by omega)⟩
    rw [difference]
    split
    · rw [if_pos (by omega)] at left
      rw [if_neg (by omega)] at right
      grind
    · rw [if_neg (by omega)] at left
      rw [if_pos (by omega)] at right
      grind

/-- With s positions, the indicator of at least j zeros in the block
is precisely the threshold at s-j nonzero targets. The conditions
1 ≤ j ≤ s ensure that its highest difference is nonzero. -/
theorem threshold_bound (ps : List Position) (hs : ∀ p ∈ ps, separated p)
    (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ ps.length)
    {d : Nat} {f : List State → Rat} (hf : Degree ps d f)
    (hagrees : ∀ xs, valid ps xs →
      f xs = if nonzeroCount ps xs ≤ ps.length-j then 1 else 0) :
    ps.length + pairs ps ≤ d := by
  apply lower_bound ps hs (threshold (ps.length-j)) _ hf hagrees
  cases h : ps.length with
  | zero => omega
  | succ n =>
    have hd := threshold_sign n (n+1-j) 0 (by omega) (by omega)
    split at hd <;> grind

#print axioms cost_formula
#print axioms pair_kills_query
#print axioms test_congr
#print axioms kills_lower_degree
#print axioms test_count
#print axioms factors_nonzero
#print axioms lower_bound
#print axioms threshold_bound

end GridDegree
