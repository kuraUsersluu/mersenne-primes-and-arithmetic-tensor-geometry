import FourNonadaptive

/-!
# Fixed observations at multiplicities at least 3D and 4D

Only two sets of four orders need a different multiplier from the
one used for smaller targets. Each of the two ranges has an explicit
pair of inputs at the first size where the largest orders fail.
-/

namespace FourHigherFixed
open PowerMoments MixedMoments FourNonadaptive

private def target (large : Bool) : Nat := if large then 150994944 else 113246208

private def room (large : Bool) : Nat := if large then 333577 else 333584

/-- Coefficients in increasing degree, multiplied by 2^i-X. -/
private def factor (P : List Int) (i : Nat) :=
  List.zipWith (· - ·) (P.map (fun x => 2^i * x) ++ [0]) (0 :: P)

private def difference (large : Bool) (is : List Nat) :=
  let R : List Int :=
    if is = [7,6,5,4] then
      if large then [36,1,-14,-13,-9,-1] else [27,3,-7,-13,-9,-1]
    else if is = [7,6,5,3] then [18,-11,-6,-1]
    else [9,-3,-2,-1,-2,-1]
  is.foldl factor R

private def positive (large : Bool) (is : List Nat) :=
  (difference large is).zipIdx.map (fun (x,i) => (i,x.toNat))

private def negative (large : Bool) (is : List Nat) :=
  (difference large is).zipIdx.map (fun (x,i) => (i,(-x).toNat))

private def mask (a b c d e f g : Bool) : Nat → Bool
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | 7 => g
  | _ => false

private def check (large : Bool) (is : List Nat) : Prop :=
  let xs := positive large is
  let ys := negative large is
  is.length = 4 →
    0 < ones xs ∧ ones xs ≤ target large ∧ ones xs % 36 = 0 ∧ ones ys = 0 ∧
    moment xs 0 = moment ys 0 ∧ moment xs 0 ≤ ones xs + room large ∧
    (is ≠ [7,6,5,4] → moment xs 0 ≤ ones xs + 315663) ∧
    ∀ r ∈ is, moment xs r = moment ys r

private instance (large : Bool) (is : List Nat) : Decidable (check large is) := by
  unfold check
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem numerical (large : Bool) (p : Nat → Bool) :
    check large (orders.filter p) := by
  have cases (a b c d e f g : Bool) : check large (orders.filter (mask a b c d e f g)) := by
    cases large <;> revert a b c d e f g <;> decide +kernel
  exact cases (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)

private def pad (u w : Nat) (xs : List (Nat × Nat)) :=
  (0,u) :: (1,w) :: xs

private theorem pad_moment (u w : Nat) (xs : List (Nat × Nat)) (r : Nat) :
    moment (pad u w xs) r = u + (w * 2^r + moment xs r) := by
  simp [pad, moment]

private theorem pad_ones (u w : Nat) (xs : List (Nat × Nat)) :
    ones (pad u w xs) = u + ones xs := by
  simp [pad, ones]

private theorem witness (large : Bool) (js : List Nat) (hj : js.length ≤ 4)
    (ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7)
    (N t : Nat) (ht : target large ≤ t) (hn : t + room large ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      ∀ r ∈ js, moment xs r = moment ys r := by
  obtain ⟨p, h4, hs⟩ := subset js hj ho
  let is := orders.filter p
  let xs := positive large is
  let ys := negative large is
  obtain ⟨hpos, hmax, hres, he, heq, hsize, _, hm⟩ := numerical large p h4
  let u := t - ones xs
  let w := N - (u + moment xs 0)
  have hx : ones xs ≤ t := Nat.le_trans hmax ht
  have hu : u + ones xs = t := Nat.sub_add_cancel hx
  have hl : u + moment xs 0 ≤ N := by
    calc
      _ ≤ u + (ones xs + room large) := Nat.add_le_add_left hsize u
      _ = t + room large := by rw [← Nat.add_assoc, hu]
      _ ≤ N := hn
  have hw : u + (w + moment xs 0) = N := by unfold w; omega
  refine ⟨pad u w xs,pad u w ys,?_,?_,?_,?_,?_,?_⟩
  · rw [pad_moment, Nat.pow_zero, Nat.mul_one, hw]
  · rw [pad_moment, Nat.pow_zero, Nat.mul_one, ← heq]
    exact hw
  · rw [pad_ones, hu]
  · rw [pad_ones, he, Nat.add_zero]
    exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right hpos) hu
  · rw [pad_ones, pad_ones, he, Nat.add_zero, Nat.add_mod u (ones xs) 36,
      hres, Nat.add_zero, Nat.mod_mod]
  · intro r hr
    rw [pad_moment, pad_moment, hm r (hs r hr)]

private theorem witness_four (large : Bool) (i j k l : Fin 7) (N t : Nat)
    (ht : target large ≤ t) (hn : t + room large ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      replies (fixed i j k l) xs = replies (fixed i j k l) ys := by
  let js := [i.val+1,j.val+1,k.val+1,l.val+1]
  have ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7 := by
    intro r hr
    simp only [js,List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  obtain ⟨xs,ys,sx,sy,ox,oy,hres,hm⟩ := witness large js (by simp [js]) ho N t ht hn
  refine ⟨xs,ys,sx,sy,ox,oy,hres,?_⟩
  simp only [replies, fixed]
  rw [hm (i.val+1) (by simp [js]), hm (j.val+1) (by simp [js]),
    hm (k.val+1) (by simp [js]), hm (l.val+1) (by simp [js])]

theorem small (js : List Nat) (hj : js.length ≤ 4)
    (ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7)
    (N t : Nat) (ht : 113246208 ≤ t) (hn : t + 333584 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      ∀ r ∈ js, moment xs r = moment ys r :=
  witness false js hj ho N t ht hn

theorem small_four (i j k l : Fin 7) (N t : Nat)
    (ht : 113246208 ≤ t) (hn : t + 333584 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      replies (fixed i j k l) xs = replies (fixed i j k l) ys :=
  witness_four false i j k l N t ht hn

theorem large (js : List Nat) (hj : js.length ≤ 4)
    (ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7)
    (N t : Nat) (ht : 150994944 ≤ t) (hn : t + 333577 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      ∀ r ∈ js, moment xs r = moment ys r :=
  witness true js hj ho N t ht hn

theorem large_four (i j k l : Fin 7) (N t : Nat)
    (ht : 150994944 ≤ t) (hn : t + 333577 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      replies (fixed i j k l) xs = replies (fixed i j k l) ys :=
  witness_four true i j k l N t ht hn

#print axioms small
#print axioms small_four
#print axioms large
#print axioms large_four
end FourHigherFixed
