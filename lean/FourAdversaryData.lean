import MixedMoments

/-!
# Two families of indistinguishable inputs for four power sums

The parameter twice selects the starting multiplicity D or 2D, with
D = 9*2^22. In each family a change to the starting multiset preserves
all answers already given. A second multiset then agrees in every
requested power sum and has fewer ones.

Repeated orders are allowed. Complete the observed orders to a set of
four using the largest unused orders, then check each pair consisting
of a correction and a completed set only once.
-/

namespace FourAdversaryData
open PowerMoments

abbrev Data := List (Nat × Nat)

def target (twice : Bool) := if twice then 75497472 else 37748736

def room (twice : Bool) := if twice then 348626 else 360754

def order (i : Fin 7) := i.val + 1

/- The decimal code ab denotes a pair of orders a < b. A zero code
means that the initial multiset does not change. -/
private def pair (x y : Nat) :=
  if x = y then (if x ≥ 6 then 67 else 10*x+7)
  else 10*min x y + max x y

private def choose (twice : Bool) (i j k : Fin 7) : Nat :=
  let x := order i
  let y := order j
  let z := order k
  if x ≤ 2 then 67
  else if !twice && x ≤ 4 then 0
  else if y ≤ 2 ∨ x+y = 7 then pair x x
  else if !twice && y ≤ 4 then 0
  else if z ≤ 2 ∨ x+z = 7 ∨ y+z = 7 then pair x y
  else 0

private def keys (twice : Bool) :=
  if twice then [0,35,36,37,45,46,47,56,57,67] else [0,56,57,67]

/-- In ascending degree, add n*X^r*(1-X)*(u-X)*(v-X).
The four affected coefficients start at r = 5 or r = 10. -/
private def start (twice : Bool) (p : Nat) : List Int :=
  let u := (2:Int)^(p/10)
  let v := (2:Int)^(p%10)
  let n : Int := if p = 0 then 0 else if !twice then 2
    else if p/10 = 3 then 11 else if p/10 = 4 then 6 else 4
  let a := n*u*v
  let b := n*(u*v+u+v)
  let c := n*(1+u+v)
  if twice then [75497472,0,0,0,0,0,0,0,0,0,a,348394-b,c,232-n,0]
  else [37748736,0,0,0,12122,a,348400-b,c,232-n,0]

private def data (v : List Int) : Data := v.zipIdx.map (fun (x,i) => (i,x.toNat))

def left (twice : Bool) (i j k : Fin 7) := data (start twice (choose twice i j k))

/-- The first and second replies do not depend on future requests. -/
theorem before (twice : Bool) (i j k : Fin 7) :
    moment (left twice i j k) (order i) = moment (left twice i i i) (order i) ∧
    moment (left twice i j k) (order j) = moment (left twice i j j) (order j) := by
  cases twice
  · revert i j k
    decide +kernel
  · revert i j k
    decide +kernel

/- The four digits of c are the completed orders in increasing order. -/
private def orders (c : Nat) := [c/1000,c/100%10,c/10%10,c%10]

private def catalogue : List Nat :=
  [1234,1235,1236,1237,1245,1246,1247,1256,1257,1267,1345,1346,
   1347,1356,1357,1367,1456,1457,1467,1567,2345,2346,2347,2356,
   2357,2367,2456,2457,2467,2567,3456,3457,3467,3567,4567]

private def complete (i j k l : Fin 7) : Nat :=
  let used := [order i, order j, order k, order l]
  let all := [7,6,5,4,3,2,1]
  let fill := ((all.filter (· ∈ used)) ++ (all.filter (· ∉ used))).take 4
  ([1,2,3,4,5,6,7].filter (· ∈ fill)).foldl (fun n x => 10*n+x) 0

/-- Classify the completed sets compatible with a given correction. -/
private def permitted (twice : Bool) (p c : Nat) : Bool :=
  let is := orders c
  if p = 0 then
    if twice then
      decide (3 ≤ (is.filter (· ≥ 4)).length ∨ 3 ≤ (is.filter (fun i => i = 3 ∨ i ≥ 5)).length)
    else decide (1 ∉ is ∨ 2 ∉ is ∨ 3 ∈ is ∨ 4 ∈ is)
  else if 56 ≤ p then
    decide ((1 ∈ is ∨ 2 ∈ is) ∧ (p = 67 ∨ 5 ∈ is) ∧ (p ≠ 56 ∨ 6 ∈ is))
  else
    decide (p/10 ∈ is ∧ (p%10 = 7 ∨ p%10 ∈ is) ∧
      (1 ∈ is ∨ 2 ∈ is ∨ 7-p/10 ∈ is))

private def covers (i j k l : Fin 7) : Prop :=
  let c := complete i j k l
  c ∈ catalogue ∧ order i ∈ orders c ∧ order j ∈ orders c ∧
    order k ∈ orders c ∧ order l ∈ orders c

private instance (i j k l : Fin 7) : Decidable (covers i j k l) := by
  unfold covers
  infer_instance

private def legal (twice : Bool) (i j k l : Fin 7) : Prop :=
  let p := choose twice i j k
  p ∈ keys twice ∧ permitted twice p (complete i j k l) = true

private instance (twice : Bool) (i j k l : Fin 7) : Decidable (legal twice i j k l) := by
  unfold legal
  infer_instance

section
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def covered (i : Fin 7) : Prop :=
  ∀ j k l : Fin 7, covers i j k l ∧ legal false i j k l ∧ legal true i j k l

private instance (i : Fin 7) : Decidable (covered i) := by unfold covered; infer_instance

private theorem split7 {P : Fin 7 → Prop}
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) (p5 : P 5) (p6 : P 6) :
    ∀ i, P i := by
  intro i
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    revert i
    decide
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem case0 : covered 0 := by
  unfold covered
  apply split7
  all_goals decide +kernel
private theorem case1 : covered 1 := by
  unfold covered
  apply split7
  all_goals decide +kernel
private theorem case2 : covered 2 := by
  unfold covered
  apply split7
  all_goals decide +kernel
private theorem case3 : covered 3 := by
  unfold covered
  apply split7
  all_goals decide +kernel
private theorem case4 : covered 4 := by
  unfold covered
  apply split7
  all_goals decide +kernel
private theorem case5 : covered 5 := by
  unfold covered
  apply split7
  all_goals decide +kernel
private theorem case6 : covered 6 := by
  unfold covered
  apply split7
  all_goals decide +kernel

private theorem cases_all (i : Fin 7) : covered i :=
  split7 (P := covered) case0 case1 case2 case3 case4 case5 case6 i

end

/-- Coefficients of R, in increasing degree. For a fixed completed set
the same multiplier works for all possible earlier replies. -/
private def multiplier (twice : Bool) (c : Nat) : List Int :=
  if twice then
    if c = 4567 then [18,2,0,-1,-1,-1,-1,-6,-1,-8,-1]
    else if c ∈ [1234,1235,1236,1237] then [9,7,4,2,0,-6,-6,-4,-3,-2,-1]
    else if c ∈ [1245,1246,1247,1256,1257,1267,1345,1346,3567] then
      [9,1,-1,-1,-1,-1,-1,-1,-1,-2,-1]
    else [9,0,-1,-1,-1,-1,-1,-1,-1,-1,-1]
  else
    if c = 4567 then [9,1,0,-1,-8,-1]
    else if c = 1567 then [18,-4,-7,-4,-2,-1]
    else if c ∈ [1257,1267] then [9,0,-3,-3,-2,-1]
    else if c ∈ [1347,1356,1357,1367,1456,1457,1467] then [9,-2,-3,-2,-1,-1]
    else [9,1,-3,-4,-2,-1]

private def factor (v : List Int) (i : Nat) :=
  List.zipWith (· - ·) (v.map (fun x => 2^i * x) ++ [0]) (0 :: v)

private def other (twice : Bool) (p c : Nat) :=
  let v := (orders c).foldl factor (multiplier twice c)
  List.zipWith (· - ·) (start twice p) v

/-- Check the signs before taking natural multiplicities, then verify
the size, the residue and all four raw power sums on the lists. -/
private def agree (twice : Bool) (p c : Nat) : Prop :=
  let v := start twice p
  let w := other twice p c
  let xs := data v
  let ys := data w
  (∀ x ∈ v, 0 ≤ x) ∧ (∀ x ∈ w, 0 ≤ x) ∧
  moment xs 0 = target twice + room twice ∧ moment ys 0 = target twice + room twice ∧
  ones xs = target twice ∧ ones ys < target twice ∧
  ones xs % 36 = ones ys % 36 ∧ ∀ i ∈ orders c, moment xs i = moment ys i

private instance (twice : Bool) (p c : Nat) : Decidable (agree twice p c) := by
  unfold agree
  dsimp only
  infer_instance

private def verify (twice : Bool) (p : Nat) : Prop :=
  ∀ c ∈ catalogue, permitted twice p c = true → agree twice p c

private instance (twice : Bool) (p : Nat) : Decidable (verify twice p) := by
  unfold verify
  infer_instance

section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem first0 : verify false 0 := by decide +kernel
private theorem first56 : verify false 56 := by decide +kernel
private theorem first57 : verify false 57 := by decide +kernel
private theorem first67 : verify false 67 := by decide +kernel
private theorem second0 : verify true 0 := by decide +kernel
private theorem second35 : verify true 35 := by decide +kernel
private theorem second36 : verify true 36 := by decide +kernel
private theorem second37 : verify true 37 := by decide +kernel
private theorem second45 : verify true 45 := by decide +kernel
private theorem second46 : verify true 46 := by decide +kernel
private theorem second47 : verify true 47 := by decide +kernel
private theorem second56 : verify true 56 := by decide +kernel
private theorem second57 : verify true 57 := by decide +kernel
private theorem second67 : verify true 67 := by decide +kernel

end

private theorem certified (twice : Bool) (p : Nat) (hp : p ∈ keys twice) : verify twice p := by
  cases twice
  · simp only [keys, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact first0
    · exact first56
    · exact first57
    · exact first67
  · simp only [keys, if_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact second0
    · exact second35
    · exact second36
    · exact second37
    · exact second45
    · exact second46
    · exact second47
    · exact second56
    · exact second57
    · exact second67

def right (twice : Bool) (i j k l : Fin 7) :=
  data (other twice (choose twice i j k) (complete i j k l))

theorem observations (twice : Bool) (i j k l : Fin 7) :
    let xs := left twice i j k
    let ys := right twice i j k l
    moment xs 0 = target twice + room twice ∧ moment ys 0 = target twice + room twice ∧
    ones xs = target twice ∧ ones ys < target twice ∧
    ones xs % 36 = ones ys % 36 ∧
    moment xs (order i) = moment ys (order i) ∧
    moment xs (order j) = moment ys (order j) ∧
    moment xs (order k) = moment ys (order k) ∧
    moment xs (order l) = moment ys (order l) := by
  obtain ⟨hc,hf,ht⟩ := cases_all i j k l
  have hv : legal twice i j k l := by cases twice <;> assumption
  obtain ⟨ha,hi,hj,hk,hl⟩ := hc
  obtain ⟨hp,hs⟩ := hv
  obtain ⟨_,_,sx,sy,ox,oy,hr,hm⟩ := certified twice _ hp _ ha hs
  exact ⟨sx,sy,ox,oy,hr,hm _ hi,hm _ hj,hm _ hk,hm _ hl⟩

#print axioms before
#print axioms observations
end FourAdversaryData
