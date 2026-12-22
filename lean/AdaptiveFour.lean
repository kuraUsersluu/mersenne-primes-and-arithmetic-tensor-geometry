import MixedMoments

/-!
# Four adaptive exact power sums

Each pair (r,b) represents b copies of 2^r. The strategy sees the
entire exact answer to each query before choosing the next order.
It may repeat an order. Its four choices use indices in Fin 7, with
index i denoting order i.val+1.
-/

namespace AdaptiveFour
open PowerMoments MixedMoments

/-- The negative coefficients in the four largest orders, taken in
absolute value. This is the multiset before adding the common entries. -/
private def initial : List (Nat × Nat) :=
  [(0,0), (1,37978112), (2,100864), (3,0), (4,15991), (5,0), (6,1)]

/-- Add 7(X³-X)(u-X)(v-X). The evaluations at u and v are preserved. -/
private def change (u v : Nat) : List (Nat × Nat) :=
  [(0,0), (1,37978112-7*u*v), (2,100864+7*(u+v)),
   (3,7*(u*v-1)), (4,15991-7*(u+v)), (5,7), (6,1)]

private def order (i : Fin 7) := i.val + 1

private def extend (i : Fin 7) :=
  if order i = 7 then change 64 128 else change (2^order i) 128

/-- At the first order below four, keep the old answers by using the
previous orders in the change. If needed, add the largest unused order. -/
private def left (i j k : Fin 7) : List (Nat × Nat) :=
  if order i < 4 then change 64 128
  else if order j < 4 then extend i
  else if order k < 4 then
    if i = j then extend i else change (2^order i) (2^order j)
  else initial

/-- Fill the queried set to four distinct orders, largest unused first. -/
private def complete (i j k l : Fin 7) : List Nat :=
  let used := [order i, order j, order k, order l]
  let all := [7,6,5,4,3,2,1]
  ((all.filter (· ∈ used)) ++ (all.filter (· ∉ used))).take 4

/-- Add (9-8X-X²) times the four factors 2^j-X. Group the first
two roots and the last two to form their elementary symmetric sums. -/
private def right (i j k l : Fin 7) : List (Nat × Nat) :=
  let is := complete i j k l
  let a := 2^(is.getD 0 0)
  let b := 2^(is.getD 1 0)
  let c := 2^(is.getD 2 0)
  let d := 2^(is.getD 3 0)
  let e₁ := a+b+c+d
  let e₂ := a*b+c*d+(a+b)*(c+d)
  let e₃ := a*b*(c+d)+c*d*(a+b)
  let e₄ := a*b*c*d
  (left i j k).map (fun (r,n) => (r, match r with
    | 0 => n + 9*e₄
    | 1 => n - (8*e₄+9*e₃)
    | 2 => n + 9*e₂ + 8*e₃ - e₄
    | 3 => n + e₃ - (8*e₂+9*e₁)
    | 4 => n + 9 + 8*e₁ - e₂
    | 5 => n + e₁ - 8
    | _ => n - 1))

/-- A reply already given does not change when the next order arrives. -/
private theorem before (i j k : Fin 7) :
    moment (left i j k) (order i) = moment (left i i i) (order i) ∧
    moment (left i j k) (order j) = moment (left i j j) (order j) := by
  revert i j k
  decide +kernel

/-- Verify the actual multiplicities, sizes and four observations.
The finite check includes repeated orders and all permutations.
Separate declarations for the first order keep the working set small. -/
private def agrees (i j k l : Fin 7) : Prop :=
    let xs := left i j k
    let ys := right i j k l
    moment xs 0 = 38094968 ∧ ones xs = 0 ∧
    moment ys 0 = 38094968 ∧ 0 < ones ys ∧ ones ys % 36 = 0 ∧
    moment xs (order i) = moment ys (order i) ∧
    moment xs (order j) = moment ys (order j) ∧
    moment xs (order k) = moment ys (order k) ∧
    moment xs (order l) = moment ys (order l)

private instance (i j k l : Fin 7) : Decidable (agrees i j k l) := by
  unfold agrees
  infer_instance

section
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem row1 : ∀ j k l, agrees 0 j k l := by decide +kernel
private theorem row2 : ∀ j k l, agrees 1 j k l := by decide +kernel
private theorem row3 : ∀ j k l, agrees 2 j k l := by decide +kernel
private theorem row4 : ∀ j k l, agrees 3 j k l := by decide +kernel
private theorem row5 : ∀ j k l, agrees 4 j k l := by decide +kernel
private theorem row6 : ∀ j k l, agrees 5 j k l := by decide +kernel
private theorem row7 : ∀ j k l, agrees 6 j k l := by decide +kernel

end

private theorem observations (i j k l : Fin 7) : agrees i j k l := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    revert i
    decide
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row1 j k l
  · exact row2 j k l
  · exact row3 j k l
  · exact row4 j k l
  · exact row5 j k l
  · exact row6 j k l
  · exact row7 j k l

/-- Add t ones and w twos to the two inputs. -/
private def addCommon (t w : Nat) (xs : List (Nat × Nat)) :=
  (0,t) :: (1,w) :: xs

private theorem add_moment (t w : Nat) (xs : List (Nat × Nat)) (r : Nat) :
    moment (addCommon t w xs) r = t + (w * 2^r + moment xs r) := by
  simp [addCommon, moment]

private theorem add_ones (t w : Nat) (xs : List (Nat × Nat)) :
    ones (addCommon t w xs) = t + ones xs := by
  simp [addCommon, ones]

private theorem after (t w : Nat) (i j k : Fin 7) :
    moment (addCommon t w (left i j k)) (order i) =
      moment (addCommon t w (left i i i)) (order i) ∧
    moment (addCommon t w (left i j k)) (order j) =
      moment (addCommon t w (left i j j)) (order j) := by
  rw [add_moment, add_moment, add_moment, add_moment, (before i j k).1, (before i j k).2]
  exact ⟨rfl,rfl⟩

private theorem repeat_replies (s : Strategy) (xs ys : List (Nat × Nat))
    (i j k l : Fin 7) (hi : s.first = i)
    (hj : s.second (moment xs (order i)) = j)
    (hk : s.third (moment xs (order i)) (moment xs (order j)) = k)
    (hl : s.fourth (moment xs (order i)) (moment xs (order j)) (moment xs (order k)) = l)
    (ha : moment xs (order i) = moment ys (order i))
    (hb : moment xs (order j) = moment ys (order j))
    (hc : moment xs (order k) = moment ys (order k))
    (hd : moment xs (order l) = moment ys (order l)) :
    replies s xs = replies s ys := by
  unfold order at *
  unfold replies
  dsimp only
  rw [hi, ← ha, hj, ← hb, hk, ← hc, hl, ← hd]

/-- Even when the number of ones modulo 36 is supplied, a deterministic
strategy cannot decide whether the count is t at these sizes. -/
theorem adaptive_four (s : Strategy) (N t : Nat) (h : t + 38094968 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ t < ones ys ∧
      ones xs % 36 = ones ys % 36 ∧ replies s xs = replies s ys := by
  let w := N - (t + 38094968)
  let i := s.first
  let a := moment (addCommon t w (left i i i)) (order i)
  let j := s.second a
  let b := moment (addCommon t w (left i j j)) (order j)
  let k := s.third a b
  let xs := addCommon t w (left i j k)
  let l := s.fourth a b (moment xs (order k))
  let ys := addCommon t w (right i j k l)
  obtain ⟨sx,ox,sy,oy,hy,hi,hj,hk,hl⟩ := observations i j k l
  have ha : moment xs (order i) = a := (after t w i j k).1
  have hb : moment xs (order j) = b := (after t w i j k).2
  refine ⟨xs,ys,?_,?_,?_,?_,?_,?_⟩
  · rw [add_moment, sx, Nat.pow_zero, Nat.mul_one]
    unfold w
    omega
  · rw [add_moment, sy, Nat.pow_zero, Nat.mul_one]
    unfold w
    omega
  · rw [add_ones, ox, Nat.add_zero]
  · rw [add_ones]
    exact Nat.lt_add_of_pos_right oy
  · rw [add_ones, add_ones, ox, Nat.add_zero, Nat.add_mod t (ones _) 36, hy,
      Nat.add_zero, Nat.mod_mod]
  · exact repeat_replies s xs ys i j k l rfl
      (by rw [ha]) (by rw [ha,hb]) (by rw [ha,hb])
      (by rw [add_moment, add_moment, hi]) (by rw [add_moment, add_moment, hj])
      (by rw [add_moment, add_moment, hk]) (by rw [add_moment, add_moment, hl])

#print axioms adaptive_four

end AdaptiveFour
