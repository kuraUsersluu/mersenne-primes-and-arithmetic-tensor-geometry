import AdaptiveFour

/-!
# Four fixed power sums at a large target

For four orders known before the observations, the second input can
have fewer ones. The two multisets are the positive and negative parts
of an integer polynomial with four prescribed roots, with common padding.
The order attached to an index i : Fin 7 is i.val+1.
-/

namespace FourNonadaptive
open PowerMoments MixedMoments

def orders := [7,6,5,4,3,2,1]

/-- Coefficients in increasing degree, multiplied by 2^i-X. -/
private def factor (P : List Int) (i : Nat) :=
  List.zipWith (· - ·) (P.map (fun x => 2^i * x) ++ [0]) (0 :: P)

private def difference (is : List Nat) :=
  let R : List Int := if is = [7,6,5,4] then [9,-8,-1] else [9,-3,-2,-1,-2,-1]
  is.foldl factor R

private def positive (is : List Nat) :=
  (difference is).zipIdx.map (fun (x,i) => (i,x.toNat))

private def negative (is : List Nat) :=
  (difference is).zipIdx.map (fun (x,i) => (i,(-x).toNat))

private def mask (a b c d e f g : Bool) : Nat → Bool
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | 7 => g
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Check the 35 distinct four-element sets. The positive mass away
from the constant term is at most 345036 for all but the largest set. -/
private theorem numerical (a b c d e f g : Bool) :
    let is := orders.filter (mask a b c d e f g)
    let xs := positive is
    let ys := negative is
    is.length = 4 →
      0 < ones xs ∧ ones xs ≤ 37748736 ∧ ones xs % 36 = 0 ∧ ones ys = 0 ∧
      moment xs 0 = moment ys 0 ∧ moment xs 0 ≤ ones xs + 346232 ∧
      (is ≠ [7,6,5,4] → moment xs 0 ≤ ones xs + 345036) ∧
      ∀ r ∈ is, moment xs r = moment ys r := by
  revert a b c d e f g
  decide +kernel

private theorem check (p : Nat → Bool) :
    let is := orders.filter p
    let xs := positive is
    let ys := negative is
    is.length = 4 →
      0 < ones xs ∧ ones xs ≤ 37748736 ∧ ones xs % 36 = 0 ∧ ones ys = 0 ∧
      moment xs 0 = moment ys 0 ∧ moment xs 0 ≤ ones xs + 346232 ∧
      (is ≠ [7,6,5,4] → moment xs 0 ≤ ones xs + 345036) ∧
      ∀ r ∈ is, moment xs r = moment ys r := by
  have equal : orders.filter p =
      orders.filter (mask (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) := rfl
  dsimp only
  rw [equal]
  exact numerical _ _ _ _ _ _ _

/-- Complete repeated orders by the largest unused ones. -/
private def filled (p : Nat → Bool) : Nat → Bool :=
  let is := (orders.filter p ++ orders.filter (fun r => !(p r))).take 4
  fun r => decide (r ∈ is)

private theorem cover_mask (a b c d e f g : Bool) :
    let p := mask a b c d e f g
    let is := orders.filter (filled p)
    (orders.filter p).length ≤ 4 →
      is.length = 4 ∧ ∀ r ∈ orders.filter p, r ∈ is := by
  revert a b c d e f g
  decide +kernel

private theorem cover (p : Nat → Bool) (hp : (orders.filter p).length ≤ 4) :
    (orders.filter (filled p)).length = 4 ∧
      ∀ r ∈ orders.filter p, r ∈ orders.filter (filled p) := by
  exact cover_mask (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) hp

private theorem length_bound (is js : List Nat) (hn : is.Nodup)
    (hs : ∀ i ∈ is, i ∈ js) : is.length ≤ js.length := by
  induction is generalizing js with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at hn
    have hi := hs i (by simp)
    have ht := ih (js.erase i) hn.2 (by
      intro j hj
      have hne : j ≠ i := by rintro rfl; exact hn.1 hj
      exact (List.mem_erase_of_ne hne).mpr (hs j (by simp [hj])))
    rw [List.length_erase_of_mem hi] at ht
    have := List.length_pos_of_mem hi
    rw [List.length_cons]
    omega

/-- Extend at most four requested orders, allowing repetitions, to a
set of four distinct orders from one through seven. -/
theorem subset (js : List Nat) (hj : js.length ≤ 4)
    (ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7) :
    ∃ p : Nat → Bool, (orders.filter p).length = 4 ∧
       ∀ r ∈ js, r ∈ orders.filter p := by
  let p : Nat → Bool := fun r => decide (r ∈ js)
  have hn : (orders.filter p).Nodup :=
    List.Nodup.sublist List.filter_sublist (by decide : orders.Nodup)
  have hl := length_bound (orders.filter p) js hn (fun _ h =>
    of_decide_eq_true (List.mem_filter.mp h).2)
  obtain ⟨h4, hs⟩ := cover p (Nat.le_trans hl hj)
  refine ⟨filled p,h4,fun r hr => hs r (List.mem_filter.mpr ⟨?_,decide_eq_true hr⟩)⟩
  have := ho r hr
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false]
  omega

private def pad (u w : Nat) (xs : List (Nat × Nat)) :=
  (0,u) :: (1,w) :: xs

private theorem pad_moment (u w : Nat) (xs : List (Nat × Nat)) (r : Nat) :
    moment (pad u w xs) r = u + (w * 2^r + moment xs r) := by
  simp [pad, moment]

private theorem pad_ones (u w : Nat) (xs : List (Nat × Nat)) :
    ones (pad u w xs) = u + ones xs := by
  simp [pad, ones]

/-- Four or fewer fixed orders, with repetitions permitted. The first
multiset has exactly t ones and the second has strictly fewer. -/
theorem fixed_orders (js : List Nat) (hj : js.length ≤ 4)
    (ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7)
    (N t : Nat) (ht : 37748736 ≤ t) (hn : t + 346232 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      ∀ r ∈ js, moment xs r = moment ys r := by
  obtain ⟨p, h4, hs⟩ := subset js hj ho
  let is := orders.filter p
  let xs := positive is
  let ys := negative is
  obtain ⟨hpos, hmax, hres, he, heq, hsize, _, hm⟩ := check p h4
  let u := t - ones xs
  let w := N - (u + moment xs 0)
  have hx : ones xs ≤ t := Nat.le_trans hmax ht
  have hu : u + ones xs = t := Nat.sub_add_cancel hx
  have hl : u + moment xs 0 ≤ N := by
    calc
      _ ≤ u + (ones xs + 346232) := Nat.add_le_add_left hsize u
      _ = t + 346232 := by rw [← Nat.add_assoc, hu]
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

/-- The four requested orders are fixed independently of the answers. -/
def fixed (i j k l : Fin 7) : Strategy :=
  ⟨i, fun _ => j, fun _ _ => k, fun _ _ _ => l⟩

/-- The two inputs give identical replies in the strategy representation. -/
theorem fixed_four (i j k l : Fin 7) (N t : Nat)
    (ht : 37748736 ≤ t) (hn : t + 346232 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧ ones xs % 36 = ones ys % 36 ∧
      replies (fixed i j k l) xs = replies (fixed i j k l) ys := by
  let js := [i.val+1,j.val+1,k.val+1,l.val+1]
  have ho : ∀ r ∈ js, 1 ≤ r ∧ r ≤ 7 := by
    intro r hr
    simp only [js,List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  obtain ⟨xs,ys,sx,sy,ox,oy,hres,hm⟩ := fixed_orders js (by simp [js]) ho N t ht hn
  refine ⟨xs,ys,sx,sy,ox,oy,hres,?_⟩
  simp only [replies, fixed]
  rw [hm (i.val+1) (by simp [js]), hm (j.val+1) (by simp [js]),
    hm (k.val+1) (by simp [js]), hm (l.val+1) (by simp [js])]

#print axioms subset
#print axioms fixed_orders
#print axioms fixed_four

end FourNonadaptive
