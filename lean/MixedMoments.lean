import ZhouProduct
import MersenneMoments

/-!
Five power sums and a count modulo 36, as in the corollary on orders three through seven. Each pair (r,b) represents b copies
of 2^r. The polynomial X^3 (X-2)(X-4)(X-8)(X-16) has value 315 at 1.
The terms with opposite signs are placed on opposite sides of the congruence.
-/
namespace MixedMoments
open PowerMoments

def digits (i : Nat) : Nat := 25 - triangle (7-i)

theorem precisions : [3,4,5,6,7].map digits = [15,19,22,24,25] := by decide

def supplied (C D : Nat → Nat) : Prop :=
  ∀ i, 3 ≤ i → i ≤ 7 → C i % 2^digits i = D i % 2^digits i

def test (C : Nat → Nat) : Prop :=
  (C 7 + 280*C 5 + 1024*C 3) % 2^25 = (9765 + 30*C 6 + 960*C 4) % 2^25

private theorem plus {a b c d : Nat} (h : a % 2^25 = b % 2^25)
    (h' : c % 2^25 = d % 2^25) : (a+c) % 2^25 = (b+d) % 2^25 := by
  rw [Nat.add_mod, h, h', ← Nat.add_mod]

private theorem large {r i c d : Nat} (hc : 2^d ∣ c) (h : 25 ≤ d + r*i) :
    c * (2^r)^i % 2^25 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.dvd_trans (Nat.pow_dvd_pow 2 h)
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_dvd_mul_right hc _

private theorem entry (r : Nat) :
    ((2^r)^7 + 280*(2^r)^5 + 1024*(2^r)^3) % 2^25 =
    ((if r=0 then 315 else 0) + 30*(2^r)^6 + 960*(2^r)^4) % 2^25 := by
  by_cases h : r < 5
  · have small : ∀ j : Fin 5,
        ((2^j.val)^7 + 280*(2^j.val)^5 + 1024*(2^j.val)^3) % 2^25 =
        ((if j.val=0 then 315 else 0) + 30*(2^j.val)^6 + 960*(2^j.val)^4) % 2^25 := by
      decide +kernel
    exact small ⟨r,h⟩
  rw [if_neg (by omega : r ≠ 0)]
  have e7 : (2^r)^7 % 2^25 = 0 := by
    rw [← Nat.pow_mul]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ (by omega))
  have e5 := large (r:=r) (i:=5) (by decide : 2^3 ∣ 280) (by omega)
  have e3 := large (r:=r) (i:=3) (by decide : 2^10 ∣ 1024) (by omega)
  have e6 := large (r:=r) (i:=6) (by decide : 2^1 ∣ 30) (by omega)
  have e4 := large (r:=r) (i:=4) (by decide : 2^6 ∣ 960) (by omega)
  exact plus (plus e7 (e5.trans e6.symm)) (e3.trans e4.symm)

private theorem term (r b : Nat) :
    (b*(2^r)^7 + 280*(b*(2^r)^5) + 1024*(b*(2^r)^3)) % 2^25 =
    (315*(if r=0 then b else 0) + 30*(b*(2^r)^6) + 960*(b*(2^r)^4)) % 2^25 := by
  have eq : b*((2^r)^7 + 280*(2^r)^5 + 1024*(2^r)^3) % 2^25 =
      b*((if r=0 then 315 else 0) + 30*(2^r)^6 + 960*(2^r)^4) % 2^25 := by
    rw [Nat.mul_mod, entry, ← Nat.mul_mod]
  have he : b*(if r=0 then 315 else 0) = 315*(if r=0 then b else 0) := by
    split <;> simp [Nat.mul_comm]
  simp only [Nat.mul_add, he, Nat.mul_left_comm b 280, Nat.mul_left_comm b 1024,
    Nat.mul_left_comm b 30, Nat.mul_left_comm b 960] at eq
  exact eq

theorem congruence (xs : List (Nat × Nat)) :
    (moment xs 7 + 280*moment xs 5 + 1024*moment xs 3) % 2^25 =
    (315*ones xs + 30*moment xs 6 + 960*moment xs 4) % 2^25 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,b⟩
    simp only [moment, ones, Nat.mul_add]
    have h := plus (term r b) ih
    exact (congrArg (fun n : Nat => n % 2^25) (by ac_rfl : _ = _)).trans
      (h.trans (congrArg (fun n : Nat => n % 2^25) (by ac_rfl : _ = _)))

private theorem scale {x y c h : Nat} (he : x % 2^h = y % 2^h)
    (hh : h ≤ 25) (hc : 2^(25-h) ∣ c) : c*x % 2^25 = c*y % 2^25 := by
  have hm : 2^25 = 2^(25-h)*2^h := by rw [← Nat.pow_add, Nat.sub_add_cancel hh]
  obtain ⟨a,ha⟩ := hc
  have e : 2^(25-h)*x % 2^25 = 2^(25-h)*y % 2^25 := by
    rw [hm, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, he]
  rw [ha, Nat.mul_comm _ a, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod, e, ← Nat.mul_mod]

theorem supplied_iff {C D : Nat → Nat} (hs : supplied C D) : test C ↔ test D := by
  have h7 : C 7 % 2^25 = D 7 % 2^25 := hs 7 (by decide) (by decide)
  have h5 := scale (c:=280) (hs 5 (by decide) (by decide)) (by decide) (by decide)
  have h3 := scale (c:=1024) (hs 3 (by decide) (by decide)) (by decide) (by decide)
  have h6 := scale (c:=30) (hs 6 (by decide) (by decide)) (by decide) (by decide)
  have h4 := scale (c:=960) (hs 4 (by decide) (by decide)) (by decide) (by decide)
  unfold test
  rw [plus (plus h7 h5) h3, plus (plus (by rfl : 9765 % 2^25 = 9765 % 2^25) h6) h4]

private theorem separate (z a b : Nat) (hz : z < 9*2^25) :
    z = 31 ↔ z%36 = 31 ∧ (315*z+a+b)%2^25 = (9765+a+b)%2^25 := by
  constructor
  · rintro rfl
    exact ⟨by decide, rfl⟩
  · rintro ⟨h36,h⟩
    have hc : z*315 % 2^25 = 31*315 % 2^25 := by omega
    have hm := PrimeArithmetic.cancelMod (by decide : (2^25).Coprime 315) hc
    have he := Nat.mod_add_div z (2^25)
    have hl : z / 2^25 < 9 := by omega
    have all : ∀ i : Fin 9, (31 + 2^25*i.val)%36 = 31 → i.val = 0 := by decide
    have hh := all ⟨z / 2^25,hl⟩
    dsimp only at hh
    omega

/-- With the residue of the count modulo 36, these five precisions decide
whether the count equals 31 for any size below 9 times 2^25. -/
theorem five (xs : List (Nat × Nat)) (bound : moment xs 0 < 9*2^25)
    (C : Nat → Nat) (hs : supplied C (moment xs)) :
    ones xs = 31 ↔ ones xs % 36 = 31 ∧ test C := by
  rw [supplied_iff hs, test, congruence]
  exact separate _ _ _ (Nat.lt_of_le_of_lt (ones_le xs) bound)

open Dyadic ZhouProduct ProductCount

/-- The residue of the count from the product and its binary length. -/
theorem fourth_mod :
    Zhou.count 4 % 36 = 31 ↔
      (38 * totalProduct G 16 16 ^ 2) % 135 = 2^(bits (totalProduct G 16 16)) % 135 := by
  have hs : (hits 16 16).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range' ..)
  have hp : ∀ p ∈ hits 16 16, 1 < p ∧ p%2=1 ∧ p%3 ≠ 0 := by
    intro p h
    obtain ⟨hm,he⟩ := List.mem_filter.mp h
    obtain ⟨j,_,hj⟩ := List.mem_range'.mp hm
    exact hit_good (by omega) he
  have hc := countMod36 _ 31 hs hp
  have he : (hits 16 16).length = Zhou.count 4 := hits_block 4 (by decide)
  rw [he, Nat.mul_mod (2^31), show 2^31%135 = 38 by decide, Nat.mul_mod_mod] at hc
  rw [R_hits G extract _ _ (by decide), hc]
  exact eq_comm

/-- Application to the interval of index four. The size estimate is
discharged independently by CandidateBound.candidates_lt. -/
theorem fourth (bound : (MersenneMoments.candidates 4).length < 9*2^25)
    (C : Nat → Nat) (hs : supplied C
      (moment (MersenneMoments.entries (MersenneMoments.candidates 4)))) :
    Zhou.count 4 = 31 ↔
      (38 * totalProduct G 16 16 ^ 2) % 135 = 2^(bits (totalProduct G 16 16)) % 135 ∧
      MixedMoments.test C := by
  have h := five _ (by rw [MersenneMoments.cardinality]; exact bound) C hs
  rw [MersenneMoments.on_candidates, fourth_mod] at h
  exact h

/-- The two tests on the actual interval. The first takes the exact integer
sums. In the second the values supplied need only have the stated digits. -/
structure CountTests : Prop where
  seven_sums : Zhou.count 4 = 31 ↔
    combine (shifts 7) (moment (MersenneMoments.entries (MersenneMoments.candidates 4)))
      0 % 2^28 = 161422277
  five_supplied : ∀ C : Nat → Nat,
    supplied C (moment (MersenneMoments.entries (MersenneMoments.candidates 4))) →
    (Zhou.count 4 = 31 ↔
      (38 * totalProduct G 16 16 ^ 2) % 135 = 2^(bits (totalProduct G 16 16)) % 135 ∧ test C)

theorem tests_of_bound (h : (MersenneMoments.candidates 4).length < 2^28) : CountTests :=
  ⟨MersenneMoments.fourth h, fourth (Nat.lt_trans h (by decide))⟩

/-! Sharpness for all multisets of size 203273679.
Start with the difference polynomial b(1-X) and multiply by 2^i-X
for each order i. In the pair below, the second side has more ones. -/

private def roots (b : Nat) : List Nat → List (Nat × Nat) × List (Nat × Nat)
  | [] => ([(1,b)],[(0,b)])
  | i :: is =>
    let z := roots b is
    (copies (2^i) z.1 ++ double z.2, copies (2^i) z.2 ++ double z.1)

private def mass : List Nat → Nat
  | [] => 1
  | i :: is => (2^i+1)*mass is

private def padded (b : Nat) (orders : List Nat) :=
  let u := [(0,31),(1,203273679-31-b*mass orders)]
  (u ++ (roots b orders).1, u ++ (roots b orders).2)

/-! A common multiset for the lower bound. Its entries are the negative
part for orders 4, 5, 6, 7 padded by 31 ones and the remaining twos.
Subtract the negative part for the chosen orders, then add their positive part.
The kernel checks all 2^7 subsets, using the cases of size at most four. -/

def common : List (Nat × Nat) := [(0,31),(1,202619852),(3,653760),(5,36)]

private def coeff (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,b) :: xs => (if r=j then b else 0) + coeff r xs

private def alternative (orders : List Nat) :=
  let z := roots 36 orders
  common.map (fun u => (u.1, u.2 - coeff u.1 z.1)) ++ z.2

private def select (a b c d e f g : Bool) :=
  [1,2,3,4,5,6,7].filter (fun j => match j with
    | 1 => a | 2 => b | 3 => c | 4 => d | 5 => e | 6 => f | _ => g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem select_check (a b c d e f g : Bool) :
    let is := select a b c d e f g
    let ys := alternative is
    is.length ≤ 4 →
      moment ys 0 = 203273679 ∧ ones ys = 31+36*2^is.sum ∧
      (∀ i ∈ is, moment common i = moment ys i) := by
  revert a b c d e f g
  decide +kernel

private theorem length_bound (is js : List Nat) (hn : is.Nodup)
    (hs : ∀ i ∈ is, i ∈ js) : is.length ≤ js.length := by
  induction is generalizing js with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at hn
    have hi := hs i (by simp)
    have he := ih (js.erase i) hn.2 (by
      intro j hj
      have hne : j ≠ i := by rintro rfl; exact hn.1 hj
      exact (List.mem_erase_of_ne hne).mpr (hs j (by simp [hj])))
    rw [List.length_erase_of_mem hi] at he
    have := List.length_pos_of_mem hi
    rw [List.length_cons]
    omega

theorem common_size : moment common 0 = 203273679 ∧ ones common = 31 := by decide

/-- The same multiset on the left works for every list of up to four
orders chosen among 1 through 7. Repeated queries are allowed. -/
theorem four_insufficient (orders : List Nat) (hl : orders.length ≤ 4)
    (hu : ∀ i ∈ orders, 1 ≤ i ∧ i ≤ 7) :
    ∃ ys : List (Nat × Nat), moment ys 0 = 203273679 ∧
      ones ys ≠ 31 ∧ ones common % 36 = ones ys % 36 ∧
      ∀ i ∈ orders, moment common i = moment ys i := by
  let p := fun i : Nat => decide (i ∈ orders)
  let is := select (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)
  have mem (i : Nat) : i ∈ is ↔ i ∈ orders := by
    unfold is select
    rw [List.mem_filter]
    have small : i ∈ [1,2,3,4,5,6,7] → (match i with
        | 1 => p 1 | 2 => p 2 | 3 => p 3 | 4 => p 4
        | 5 => p 5 | 6 => p 6 | _ => p 7) = p i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
    have hp : p i = true ↔ i ∈ orders := decide_eq_true_iff
    constructor
    · rintro ⟨ha,hb⟩
      exact hp.mp ((small ha).symm.trans hb)
    · intro h
      have hm : i ∈ [1,2,3,4,5,6,7] := by
        have := hu i h
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact ⟨hm,(small hm).trans (hp.mpr h)⟩
  have hn : is.Nodup :=
    List.Nodup.sublist List.filter_sublist (by decide : ([1,2,3,4,5,6,7]:List Nat).Nodup)
  have he := length_bound is orders hn (fun i hi => (mem i).mp hi)
  obtain ⟨hs,ho,hm⟩ := select_check (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)
    (Nat.le_trans he hl)
  refine ⟨alternative is,hs,?_,?_,fun i hi => hm i ((mem i).mpr hi)⟩
  · rw [ho]
    have := Nat.two_pow_pos is.sum
    change 31 + 36*2^is.sum ≠ 31
    omega
  · rw [common_size.2,ho,Nat.add_mul_mod_self_left]

/-- Once the size and the residue are fixed, a deterministic strategy
may choose each next order as a function of all previous exact sums.
An index u : Fin 7 denotes order u.val+1. -/
structure Strategy where
  first : Fin 7
  second : Nat → Fin 7
  third : Nat → Nat → Fin 7
  fourth : Nat → Nat → Nat → Fin 7

def replies (s : Strategy) (xs : List (Nat × Nat)) : Nat × Nat × Nat × Nat :=
  let a := moment xs (s.first.val+1)
  let b := moment xs ((s.second a).val+1)
  let c := moment xs ((s.third a b).val+1)
  let d := moment xs ((s.fourth a b c).val+1)
  (a,b,c,d)

/-- Even four adaptive exact sums leave another possible multiset with
the same size, residue and replies, and a different answer to z = 31. -/
theorem adaptive_four (s : Strategy) :
    ∃ ys : List (Nat × Nat),
      moment common 0 = 203273679 ∧ moment ys 0 = 203273679 ∧
      ones common = 31 ∧ ones ys ≠ 31 ∧
      ones common % 36 = ones ys % 36 ∧ replies s common = replies s ys := by
  let i := s.first
  let a := moment common (i.val+1)
  let j := s.second a
  let b := moment common (j.val+1)
  let k := s.third a b
  let c := moment common (k.val+1)
  let l := s.fourth a b c
  let orders := [i.val+1,j.val+1,k.val+1,l.val+1]
  obtain ⟨ys,h0,h1,h2,h3⟩ := four_insufficient orders (by simp [orders]) (by
    intro t ht
    simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at ht
    omega)
  refine ⟨ys,common_size.1,h0,common_size.2,h1,h2,?_⟩
  have ha := h3 (i.val+1) (by simp [orders])
  have hb := h3 (j.val+1) (by simp [orders])
  have hc := h3 (k.val+1) (by simp [orders])
  have hd := h3 (l.val+1) (by simp [orders])
  dsimp only [i,j,k,l,a,b,c] at ha hb hc hd
  unfold replies
  dsimp only
  rw [← ha, ← hb, ← hc, ← hd]

private def omitted (k : Nat) := padded (9*2^(k-1)) ([3,4,5,6,7].erase k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem omitted_check (u : Fin 5) :
    let k := u.val+3
    let (xs,ys) := omitted k
    moment xs 0 = 203273679 ∧ moment ys 0 = 203273679 ∧
    ones xs = 31 ∧ ones ys = 31 + 9*2^24 ∧
    ones xs % 36 = ones ys % 36 ∧
    (∀ i : Fin 5, i.val+3 ≠ k → moment xs (i.val+3) = moment ys (i.val+3)) ∧
    moment xs k % 2^(digits k-1) = moment ys k % 2^(digits k-1) ∧
    moment xs k % 2^digits k ≠ moment ys k % 2^digits k := by
  revert u
  decide +kernel

/-- Lowering any one of the five precisions by one bit can change
the answer even with the four other sums given exactly. -/
theorem sharp_five {k : Nat} (hl : 3 ≤ k) (hu : k ≤ 7) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = 203273679 ∧ moment ys 0 = 203273679 ∧
      ones xs = 31 ∧ ones ys = 31 + 9*2^24 ∧
      ones xs % 36 = ones ys % 36 ∧
      (∀ i, 3 ≤ i → i ≤ 7 → i ≠ k → moment xs i = moment ys i) ∧
      moment xs k % 2^(digits k-1) = moment ys k % 2^(digits k-1) ∧
      moment xs k % 2^digits k ≠ moment ys k % 2^digits k := by
  have hh := omitted_check ⟨k-3, by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hl] at hh
  obtain ⟨s,t,a,c,e,h,he,hne⟩ := hh
  refine ⟨(omitted k).1,(omitted k).2,s,t,a,c,e,?_,he,hne⟩
  intro i hi hi' hne'
  have hh' := h ⟨i-3,by omega⟩
  dsimp only at hh'
  rw [Nat.sub_add_cancel hi] at hh'
  exact hh' hne'

#print axioms precisions
#print axioms congruence
#print axioms supplied_iff
#print axioms five
#print axioms tests_of_bound
#print axioms fourth_mod
#print axioms fourth
#print axioms common_size
#print axioms four_insufficient
#print axioms adaptive_four
#print axioms sharp_five
end MixedMoments
