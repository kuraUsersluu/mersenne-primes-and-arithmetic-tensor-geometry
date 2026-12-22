import PrecisionProducts
import PrecisionPadding

/-!
# A common bound for the first six orders

The table selects one multiplier for each subset. The lists A and B
bound the positive and negative parts, with denominator 2^21. No test
of divisibility uses rounding. Every polynomial is expanded before
taking the two parts.
-/

namespace PrecisionBase
open PowerMoments PrecisionProducts
open PrecisionPadding hiding Data

def pos : Data := [18874368,0,2859008,495936,2097152,2394112,9186,147008,2,128,0].zipIdx.map
    (fun x => (x.2,x.1))
def neg : Data := [0,20840448,499712,2166784,8704,130218,1043520,242,7744,0,1].zipIdx.map
    (fun x => (x.2,x.1))

private def multiplier (v : Nat) : List Int :=
  if v ≤ 6 then [9,-8,0,-1]
  else if v ≤ 20 then [9,-7,-1,-1]
  else if v ≤ 28 then [9,-6,-2,-1]
  else if v ≤ 31 then [9,-5,-3,-1]
  else if v ≤ 42 then [9,-4,-2,-2,-1]
  else if v ≤ 48 then [9,-3,-3,-2,-1]
  else if v ≤ 56 then [9,-2,-3,-3,-1]
  else if v ≤ 62 then [9,-1,-3,-3,-2]
  else [9,-1,-4,-3,-1]

private def mask (a b c d e f : Bool) : Nat → Bool
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | _ => false

private def factor (v : List Int) (i : Nat) :=
  List.zipWith (· - ·) (v.map (fun x => 2^i * x) ++ [0]) (0 :: v)

private def vector (is : List Nat) :=
  is.foldl factor (multiplier ((is.map (fun i => 2^(6-i))).sum))

private def side (v : List Int) := v.zipIdx.map (fun (x,i) => (i,x.toNat))

private def short (is : List Nat) : Prop :=
  let v := vector is
  let xs := side (v.map (fun a => -a))
  let ys := side v
  is.sum ≤ 21 ∧ ones xs = 0 ∧ ones ys = 9 * 2^is.sum ∧
  moment xs 0 = moment ys 0 ∧
  (∀ x ∈ xs, x.1 < 11) ∧ (∀ y ∈ ys, y.1 < 11) ∧
  (∀ j ∈ List.range 11, weight xs j * 2^21 ≤ weight neg j * 2^is.sum ∧
                       weight ys j * 2^21 ≤ weight pos j * 2^is.sum) ∧
  ∀ i ∈ orders 21, Agree is xs ys i

private instance (is : List Nat) : Decidable (short is) := by
  unfold short
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem first00 (c d e f : Bool) :
    short ((orders 6).filter (mask false false c d e f)) := by
  revert c d e f
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem first01 (c d e f : Bool) :
    short ((orders 6).filter (mask false true c d e f)) := by
  revert c d e f
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem first10 (c d e f : Bool) :
    short ((orders 6).filter (mask true false c d e f)) := by
  revert c d e f
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem first11 (c d e f : Bool) :
    short ((orders 6).filter (mask true true c d e f)) := by
  revert c d e f
  decide +kernel

private theorem first (a b c d e f : Bool) :
    short ((orders 6).filter (mask a b c d e f)) := by
  cases a <;> cases b
  · exact first00 _ _ _ _
  · exact first01 _ _ _ _
  · exact first10 _ _ _ _
  · exact first11 _ _ _ _

private theorem outside {xs : Data} {k j : Nat} (hs : supported xs k) (hl : k ≤ j) :
    weight xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    have hr : r < k := hs (r,b) (by simp)
    have ht : supported xs k := fun x h => hs x (by simp [h])
    rw [weight,if_neg (by omega),ih ht]

theorem base (p : Nat → Bool) :
    let is := (orders 6).filter p
    ∃ xs ys : Data, ones xs = 0 ∧ ones ys = 9 * 2^is.sum ∧
      moment xs 0 = moment ys 0 ∧
      supported xs 11 ∧ supported ys 11 ∧
      (∀ j, weight xs j * 2^21 ≤ weight neg j * 2^is.sum ∧
            weight ys j * 2^21 ≤ weight pos j * 2^is.sum) ∧
      ∀ i, 1 ≤ i → Agree is xs ys i := by
  let is := (orders 6).filter p
  have h : short is := first (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
  obtain ⟨ht,hx,hy,he,hs,ht',hb,hm⟩ := h
  let xs := side ((vector is).map (fun a => -a))
  let ys := side (vector is)
  refine ⟨xs,ys,hx,hy,he,hs,ht',?_,?_⟩
  · intro j
    by_cases hj : j < 11
    · exact hb j (List.mem_range.mpr hj)
    rw [outside hs (by omega),outside ht' (by omega)]
    simp
  intro i hi
  by_cases hu : i ≤ 21
  · exact hm i (mem_order.mpr ⟨hi,hu⟩)
  have hn : i ∉ is := by
    intro h
    have := mem_order.mp (List.mem_filter.mp h).1
    omega
  change Agree is xs ys i
  rw [Agree,if_neg hn]
  have hd := gain_le is i
  have huv := Int.dvd_trans (divides (show gain is i ≤ i by omega))
    (Int.dvd_sub (residue xs i) (residue ys i))
  have hz : (2:Int)^gain is i ∣ (ones ys:Int) := by
    rw [show ones ys = 9*2^is.sum from hy,Int.natCast_mul,Int.natCast_pow]
    exact Int.dvd_mul_of_dvd_right (divides hd)
  rw [show ones xs = 0 from hx,Int.natCast_zero,Int.sub_zero] at huv
  have := Int.dvd_sub huv hz
  rwa [show (moment xs i:Int) - ((moment ys i:Int) - ones ys) - ones ys =
    (moment xs i:Int) - moment ys i by omega] at this

#print axioms base
end PrecisionBase
