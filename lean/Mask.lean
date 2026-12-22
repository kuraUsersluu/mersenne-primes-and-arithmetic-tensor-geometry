import ZhouProduct

/-! Recover one bit per exponent directly from the low bits of each dyadic gcd.
This formula holds at every scale and uses no external list of Mersenne primes. -/
namespace Mask
open ProductCount Dyadic ZhouProduct

def sumPowers : List Nat → Nat
  | [] => 0
  | p :: ps => 2^p + sumPowers ps

theorem powerDiv (ps : List Nat) (a : Nat) (h : ∀ p ∈ ps, a ≤ p) :
    2^a ∣ sumPowers ps := by
  induction ps with
  | nil => exact Nat.dvd_zero _
  | cons p ps ih =>
    rw [sumPowers]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (h p (by simp)))
      (ih (fun x hx => h x (by simp [hx])))

theorem digit (ps : List Nat) (hs : ps.Pairwise (· < ·)) (j : Nat) :
    (sumPowers ps).testBit j = true ↔ j ∈ ps := by
  induction ps with
  | nil => simp [sumPowers]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    rcases powerDiv ps (p+1) (fun q hq => hs.1 q hq) with ⟨x, hx⟩
    rw [sumPowers,List.mem_cons,← ih hs.2,hx,Nat.add_comm]
    have lt : 2^p < 2^(p+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.testBit_two_pow_mul_add x lt]
    by_cases h : j < p+1
    · rw [if_pos h,Nat.testBit_two_pow,decide_eq_true_eq]
      have he : (2^(p+1)*x).testBit j = false := by
        have hm := Nat.testBit_two_pow_mul_add x (show 0 < 2^(p+1) from Nat.two_pow_pos _) j
        simpa [h] using hm
      rw [he]
      simp [eq_comm]
    · have hm := Nat.testBit_two_pow_mul_add x (show 0 < 2^(p+1) from Nat.two_pow_pos _) j
      rw [Nat.add_zero,if_neg h] at hm
      rw [if_neg h,hm]
      simp [show j ≠ p by omega]

def signed (ps : List Nat) : Int := (-1 : Int)^ps.length * (R ps : Int)

theorem expansion (ps : List Nat) (a : Nat) (h : ∀ p ∈ ps, a ≤ p) :
    (2: Int)^(2*a) ∣ signed ps - (1 - (sumPowers ps : Int)) := by
  induction ps with
  | nil => simp [signed,R,sumPowers]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have hh := Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hp)
      (powerDiv ps a (fun x hx => h x (by simp [hx])))
    rw [← Nat.pow_add,← Nat.two_mul] at hh
    have he : (2 : Int)^(2*a) ∣ 2^p * (sumPowers ps : Int) := by
      have := (Int.natCast_dvd_natCast.mpr hh)
      simpa [Int.natCast_mul,Int.natCast_pow] using this
    have hm : (M p : Int) = (2:Int)^p-1 := by
      unfold M
      rw [Int.natCast_sub (Nat.two_pow_pos _),Int.natCast_pow]
      rfl
    have hs : signed (p::ps) = (1-2^p)*signed ps := by
      unfold signed
      rw [R,List.length_cons,Int.natCast_mul,hm,Int.pow_succ]
      grind
    rw [hs,sumPowers,Int.natCast_add,Int.natCast_pow]
    have z := Int.dvd_add (Int.dvd_mul_of_dvd_right (b:=1-2^p) ih') he
    have eq : (1-2^p)*signed ps - (1-((2:Int)^p+↑(sumPowers ps))) =
        (1-2^p)*(signed ps-(1-↑(sumPowers ps)))+2^p*(↑(sumPowers ps)) := by grind
    rw [show ((2 : Nat) : Int) = 2 by rfl,eq]
    exact z

def chooseSign (g : Nat) : Int := if g%4 = 1 then g else -(g : Int)

theorem recover (ps : List Nat) (a : Nat) (ha : 2 ≤ a) (h : ∀ p ∈ ps, a ≤ p) :
    chooseSign (R ps) = signed ps := by
  have p4 : (4:Int) ∣ (sumPowers ps : Int) :=
    Int.natCast_dvd_natCast.mpr (powerDiv ps 2 (fun x hx => Nat.le_trans ha (h x hx)))
  have e : (4:Int) ∣ (2:Int)^(2*a) := by
    have hh := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (show 2 ≤ 2*a by omega))
    simpa [Int.natCast_pow] using hh
  have he := Int.dvd_trans e (expansion ps a h)
  have sign : ∀ n : Nat, (-1:Int)^n = 1 ∨ (-1:Int)^n = -1 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Int.pow_succ]
      rcases ih with eq|eq <;> simp [eq]
  unfold chooseSign
  unfold signed at he ⊢
  rcases sign ps.length with hs|hs <;> rw [hs] at he ⊢ <;>
    simp only [Int.neg_mul,Int.one_mul] at he ⊢ <;> split <;> omega

def readMask (g a : Nat) :=
  ((1-chooseSign g) % ((2:Int)^(2*a))).toNat

theorem readMask_eq (ps : List Nat) (a : Nat) (ha : 2 ≤ a) (h : ∀ p ∈ ps, a ≤ p) :
    readMask (R ps) a = sumPowers ps % 2^(2*a) := by
  unfold readMask
  rw [recover ps a ha h]
  have eq : (1-signed ps) % ((2:Int)^(2*a)) = (sumPowers ps : Int) % (2:Int)^(2*a) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
    rw [show 1-signed ps-↑(sumPowers ps) = -(signed ps-(1-↑(sumPowers ps))) by omega,
        Int.dvd_neg]
    exact expansion ps a h
  rw [eq]
  have he := Int.natCast_emod (sumPowers ps) (2^(2*a))
  rw [Int.natCast_pow] at he
  rw [show (2:Int) = ↑(2:Nat) by rfl, ← he,Int.toNat_natCast]

theorem readMask_exact (ps : List Nat) (a : Nat) (ha : 2 ≤ a) (hs : ps.Pairwise (· < ·))
    (h : ∀ p ∈ ps, a ≤ p ∧ p < 2*a) : readMask (R ps) a = sumPowers ps := by
  rw [readMask_eq ps a ha (fun p hp => (h p hp).1)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < 2*a
  · simp [hj]
  · have hbit : (sumPowers ps).testBit j = false := by
      rw [Bool.eq_false_iff]
      exact fun h0 => hj (h j ((digit ps hs j).mp h0)).2
    simp [hbit]

def mask (i : Nat) := readMask (G i) (2^i)

theorem mask_eq (i : Nat) (hi : 2 ≤ i) : mask i = sumPowers (slot i) := by
  unfold mask
  rw [extract i hi]
  apply readMask_exact
  · exact Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
  · exact List.Pairwise.filter _ (List.pairwise_lt_range' ..)
  · intro p hp
    have := slot_mem hp
    omega

theorem mask_digit (i j : Nat) (hi : 2 ≤ i) :
    (mask i).testBit j = true ↔ 2^i ≤ j ∧ j < 2^(i+1) ∧ Zhou.hit j = true := by
  rw [mask_eq _ hi,digit (slot i) (List.Pairwise.filter _ (List.pairwise_lt_range' ..)),Nat.pow_succ]
  constructor
  · intro h
    have := slot_mem h
    exact ⟨this.1,this.2,(List.mem_filter.mp h).2⟩
  · rintro ⟨h1,h2,h3⟩
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨j-2^i, by omega, by omega⟩, h3⟩

def countBits (i : Nat) := (candidates i).countP (mask i).testBit

theorem countDigit (i : Nat) (hi : 2 ≤ i) : countBits i = (slot i).length := by
  unfold countBits slot
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro j hj
  obtain ⟨k,hk,e⟩ := List.mem_range'.mp hj
  rw [mask_digit _ _ hi,Nat.pow_succ]
  rw [Nat.one_mul] at e
  simp [show 2^i ≤ j by omega,show j < 2^i*2 by omega]

def countMasks : Nat → Nat → Nat
  | _,0 => 0
  | i,m+1 => countBits i + countMasks (i+1) m

theorem countEq (i m : Nat) (hi : 2 ≤ i) : countMasks i m = (hits i m).length := by
  induction m generalizing i with
  | zero => simp [countMasks,hits]
  | succ m ih =>
    rw [countMasks,hits_step,List.length_append,countDigit i hi,ih _ (by omega)]

theorem all_blocks (n : Nat) (hn : 0 < n) : Zhou.count n = countMasks (2^n) (2^n) := by
  rw [countEq _ _ (Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hn),hits_block _ hn]

#print axioms readMask_exact
#print axioms mask_eq
#print axioms mask_digit
#print axioms countDigit
#print axioms all_blocks
#print axioms digit
#print axioms expansion
end Mask
