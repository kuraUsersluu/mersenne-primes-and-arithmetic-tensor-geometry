import ProductCount
import ZhouCounts

namespace Dyadic
open ProductCount

private theorem period (n : Nat) : 2^n % 135 = 2^(n%36) % 135 := by
  calc
    _ = 2^(n%36 + 36*(n/36)) % 135 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^36)]
      rw [show 2^36 % 135 = 1 by decide, Nat.one_pow, Nat.mod_eq_of_lt (by decide : 1 < 135)]
      simp

private theorem reduceM (n : Nat) : M n % 135 = M (n%36) % 135 := by
  have h := period n
  have h1 := Nat.two_pow_pos n
  have h2 := Nat.two_pow_pos (n%36)
  unfold M
  omega

theorem local135 (n : Nat) (hn : n % 2 = 1) (ht : n % 3 ≠ 0) :
    (2 * M n ^ 2) % 135 = 2^n % 135 := by
  have check : ∀ a : Fin 36, a.val % 2 = 1 → a.val % 3 ≠ 0 →
      (2 * M a.val ^ 2) % 135 = 2^a.val % 135 := by decide +kernel
  let a : Fin 36 := ⟨n%36, Nat.mod_lt _ (by decide)⟩
  have ha : a.val = n%36 := rfl
  have e := check a (by rw [ha]; omega) (by rw [ha]; omega)
  rw [ha] at e
  rw [period n, ← e, Nat.mul_mod, Nat.pow_mod (M n), reduceM,
      ← Nat.pow_mod, ← Nat.mul_mod]

theorem product135 (ps : List Nat)
    (hp : ∀ p ∈ ps, p%2 = 1 ∧ p%3 ≠ 0) :
    (2^ps.length * R ps ^ 2) % 135 = 2^ps.sum % 135 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have t := hp p (by simp)
    specialize ih (fun q hq => hp _ (by simp [hq]))
    rw [List.length_cons,List.sum_cons,R,Nat.pow_succ,Nat.pow_add]
    rw [show 2^ps.length * 2 * (M p * R ps)^2 =
       (2 * M p^2) * (2^ps.length * R ps^2) by grind]
    rw [Nat.mul_mod, local135 p t.1 t.2, ih, ← Nat.mul_mod]

#print axioms local135
#print axioms product135

set_option maxHeartbeats 1500000 in
private theorem order36 (u v : Nat) : 2^u % 135 = 2^v % 135 ↔ u%36 = v%36 := by
  have chk : ∀ a b : Fin 36, 2^a.val%135 = 2^b.val%135 → a.val=b.val := by decide +kernel
  rw [period u, period v]
  exact ⟨chk ⟨u%36, by omega⟩ ⟨v%36,by omega⟩, fun h => by rw [h]⟩

theorem countMod36 (ps : List Nat) (t : Nat)
    (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 1 < p ∧ p%2 = 1 ∧ p%3 ≠ 0) :
    (2^t * R ps ^ 2) % 135 = 2^(bits (R ps)) % 135 ↔ t%36 = ps.length%36 := by
  have h := product135 ps (fun p h => (hp p h).2)
  rw [bit_length ps hs (fun p h => (hp p h).1)]
  constructor
  · intro eq
    have m : 2^(t+ps.sum) % 135 = 2^(ps.length+ps.sum) % 135 := by
      rw [Nat.pow_add,Nat.mul_mod,← h,← Nat.mul_mod,
          ← Nat.mul_assoc, Nat.mul_comm (2^t) (2^ps.length),
          Nat.mul_assoc,Nat.mul_mod,eq,← Nat.mul_mod,← Nat.pow_add]
    have := (order36 _ _).mp m
    omega
  · intro e
    rw [Nat.mul_mod,(order36 _ _).mpr e,← Nat.mul_mod]
    exact h


#print axioms countMod36

theorem hit_good {p : Nat} (hp : 4 ≤ p) (hit : Zhou.hit p = true) :
    1 < p ∧ p%2 = 1 ∧ p%3 ≠ 0 := by
  have hlt : 8 < 2^p := Nat.pow_lt_pow_right (a:=2) (m:=3) (by decide) hp
  have ff := ((Zhou.hit_iff _).mp hit).2
  have he : ¬2∣p := by
    rintro ⟨b,rfl⟩
    have e : 2^(2*b)%3 = 1 := by
      rw [Nat.pow_mul, Nat.pow_mod (2^2), show 2^2%3 = 1 by decide, Nat.one_pow]
    have t := Nat.dvd_sub_mod (n:=3) (2^(2*b))
    rw [e] at t
    exact ff 3 (by unfold Zhou.M;omega) (by decide) t
  have ht : ¬3∣p := by
    rintro ⟨b,rfl⟩
    have e : 2^(3*b)%7 = 1 := by
      rw [Nat.pow_mul, Nat.pow_mod (2^3), show 2^3%7 = 1 by decide, Nat.one_pow]
    have t := Nat.dvd_sub_mod (n:=7) (2^(3*b))
    rw [e] at t
    exact ff 7 (by unfold Zhou.M;omega) (by decide) t
  omega

def candidates (i : Nat) := List.range' (2^i) (2^i)
def slot (i : Nat) := (candidates i).filter Zhou.hit
def hits (i m : Nat) :=
  (List.range' (2^i) (2^(i+m) - 2^i)).filter Zhou.hit

theorem slot_mem {i p : Nat} (h : p ∈ slot i) : 2^i ≤ p ∧ p < 2^i*2 := by
  have e := (List.mem_filter.mp h).1
  unfold candidates at e
  obtain ⟨b,hb,he⟩ := List.mem_range'.mp e
  rw [Nat.one_mul] at he
  omega

theorem hits_step (i m : Nat) : hits i (m+1) = slot i ++ hits (i+1) m := by
  have hp : 2^(i+1) ≤ 2^(i+1+m) := Nat.pow_le_pow_right (by decide) (by omega)
  have e := List.range'_append_1 (s:=2^i) (m:=2^i) (n:=2^(i+1+m) - 2^(i+1))
  rw [show 2^i+2^i = 2^(i+1) by rw [Nat.pow_succ]; omega] at e
  have he : 2^i+(2^(i+1+m)-2^(i+1)) = 2^(i+(m+1))-2^i := by
    rw [show i+(m+1) = i+1+m by omega]
    have : 2^(i+1) = 2^i*2 := Nat.pow_succ _ _
    omega
  rw [he] at e
  unfold hits slot candidates
  rw [← e,List.filter_append]

theorem R_append (u v : List Nat) : R (u++v) = R u * R v := by
  induction u <;> simp [R, *, Nat.mul_assoc]

def totalProduct (f : Nat → Nat) : Nat → Nat → Nat
  | _,0 => 1
  | i,m+1 => f i * totalProduct f (i+1) m

def weightedBits (f : Nat → Nat) : Nat → Nat → Nat
  | _,0 => 0
  | i,m+1 => 2^m*bits (f i) + weightedBits f (i+1) m

theorem R_hits (f : Nat → Nat) (hf : ∀ i, 2 ≤ i → f i = R (slot i))
    (i m : Nat) (hi : 2 ≤ i) : totalProduct f i m = R (hits i m) := by
  induction m generalizing i with
  | zero => simp [totalProduct,hits,R]
  | succ m ih =>
    rw [totalProduct,hits_step,R_append,hf i hi,ih _ (by omega)]

theorem sum_bounds (ps : List Nat) (a : Nat)
    (h : ∀ p ∈ ps, a ≤ p ∧ p < a*2) :
    a * ps.length ≤ ps.sum ∧ ps.sum ≤ (a*2-1)*ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    specialize ih (fun v hv => h v (by simp [hv]))
    rw [List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

theorem slot_bits (i : Nat) (hi : 2 ≤ i) : bits (R (slot i)) = (slot i).sum := by
  apply bit_length
  · exact List.Pairwise.filter _ (List.pairwise_lt_range' ..)
  · intro p hp
    have hb := (slot_mem hp).1
    have : 4 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) hi
    omega

theorem weight_hits (f : Nat → Nat) (hf : ∀ i, 2 ≤ i → f i = R (slot i))
    (i m : Nat) (hi : 2 ≤ i) :
    2^(i+m) * (hits i m).length ≤ 2*weightedBits f i m ∧
    weightedBits f i m ≤ (2^(i+m)-1)*(hits i m).length := by
  induction m generalizing i with
  | zero => simp [weightedBits,hits]
  | succ m ih =>
    specialize ih (i+1) (by omega)
    have h := sum_bounds (slot i) (2^i) (fun _ h => slot_mem h)
    have hl := Nat.mul_le_mul_left (2^m) h.1
    have hu := Nat.mul_le_mul_left (2^m) h.2
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm m i] at hl
    rw [← Nat.mul_assoc, Nat.mul_sub, Nat.mul_one, ← Nat.mul_assoc,
        ← Nat.pow_add, Nat.add_comm m i] at hu
    have lt : 2^m ≥ 1 := Nat.two_pow_pos _
    have hss := Nat.mul_le_mul_right (slot i).length
       (show 2^(i+m)*2-2^m ≤ 2^(i+m)*2-1 by omega)
    rw [show i+1+m = (i+m)+1 by omega, Nat.pow_succ] at ih
    rw [hits_step,List.length_append,weightedBits, hf _ hi,slot_bits _ hi,
        ← Nat.add_assoc,Nat.pow_succ, Nat.mul_add (2^(i+m)*2),
        Nat.mul_add (2^(i+m)*2-1), Nat.mul_right_comm (2^(i+m))]
    omega

#print axioms hit_good
#print axioms R_hits
#print axioms weight_hits


def test (f : Nat → Nat) (i m t : Nat) : Prop :=
  (2^t * totalProduct f i m ^ 2) % 135 = 2^(bits (totalProduct f i m)) % 135 ∧
  weightedBits f i m < 2^(i+m) * t

theorem test_iff (f : Nat → Nat) (hf : ∀ i, 2 ≤ i → f i = R (slot i))
    (i m t : Nat) (hi : 2 ≤ i) (ht : 0 < t) (ht' : t < 36) :
    (hits i m).length = t ↔ test f i m t := by
  have hp : ∀ p ∈ hits i m, 1 < p ∧ p%2 = 1 ∧ p%3 ≠ 0 := by
    intro p h
    obtain ⟨he,hp⟩ := List.mem_filter.mp h
    obtain ⟨k,_,hk⟩ := List.mem_range'.mp he
    have : 4 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) hi
    exact hit_good (by omega) hp
  have hs : (hits i m).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range' ..)
  have ⟨wl,wu⟩ := weight_hits f hf i m hi
  unfold test
  rw [R_hits f hf _ _ hi, countMod36 _ _ hs hp]
  constructor
  · intro he
    rw [he] at wu ⊢
    exact ⟨rfl,Nat.lt_of_le_of_lt wu (Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) ht)⟩
  · rintro ⟨hc, hw⟩
    have he := Nat.mul_lt_mul_of_pos_left hw (show 0 < 2 by decide)
    rw [Nat.mul_left_comm 2 (2^(i+m)) t] at he
    have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt wl he)
    omega

theorem hits_block (j : Nat) (hj : 0 < j) :
    (hits (2^j) (2^j)).length = Zhou.count j := by
  have hn : Zhou.hit (Zhou.Y j) = false := by
    cases j with
    | zero => omega
    | succ k => exact Zhou.right_endpoint k
  have he : 2^j + 2^j = 2^(j+1) := by rw [Nat.pow_succ]; omega
  have hy := Zhou.Y_lt j
  unfold hits
  rw [he]
  change ((List.range' (Zhou.Y j) (Zhou.Y (j+1)-Zhou.Y j)).filter _).length = _
  have hb : Zhou.Y (j+1)-Zhou.Y j = (Zhou.Y (j+1)-(Zhou.Y j+1))+1 := by omega
  rw [hb,List.range'_succ,List.filter_cons_of_neg (by simp [hn])]
  exact List.countP_eq_length_filter.symm

theorem fourth_test (f : Nat → Nat) (hf : ∀ i, 2 ≤ i → f i = R (slot i)) :
    Zhou.count 4 = 31 ↔ test f 16 16 31 := by
  rw [← hits_block 4 (by decide)]
  exact test_iff f hf _ _ _ (by decide) (by decide) (by decide)

#print axioms test_iff
#print axioms hits_block
#print axioms fourth_test

end Dyadic
