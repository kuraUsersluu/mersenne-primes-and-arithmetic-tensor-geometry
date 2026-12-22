import TotalPrecision
import PrecisionPair

/-!
# Counting ones from low digits at a fixed multiset size

The observations are the number of ones modulo 36 and prescribed low
digits of the first m power sums. An input is a list of pairs
(exponent, multiplicity). We first prove a criterion for any target t
and then specialize to the two precision budgets for t = 31.
-/

namespace PrecisionDecision
open PowerMoments PowerSamples TotalPrecision

abbrev Data := List (Nat × Nat)

def observations (m : Nat) (b : Nat → Nat) (xs : Data) : Nat × (Fin m → Nat) :=
  (ones xs % 36, fun i => moment xs (i.val+1) % 2^b (i.val+1))

def Decides (m : Nat) (b : Nat → Nat) (t N U : Nat) : Prop :=
  ∃ read : Nat × (Fin m → Nat) → Prop, ∀ xs : Data,
    moment xs 0 = N → ones xs ≤ U → (read (observations m b xs) ↔ ones xs = t)

abbrev answer := observations 7

abbrev Determines (b : Nat → Nat) (U : Nat) := Decides 7 b 31 203273679 U

private theorem binary (xs : Data) (i : Nat) : sumAt 2 i xs = moment xs i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,b⟩
    rw [sumAt, moment, ih]

private theorem residue_le {z t h : Nat} (hz : z < t + 9*2^h)
    (h36 : z%36 = t%36) (hh : z%2^h = t%2^h) : z ≤ t := by
  have h9 := Nat.dvd_trans (by decide : 9 ∣ 36) (PrimeArithmetic.dvd_sub_of_mod_eq h36.symm)
  have hd := PrimeArithmetic.dvd_sub_of_mod_eq hh.symm
  have hc := ((by decide : Nat.Coprime 9 2).pow_right h).mul_dvd_of_dvd_of_dvd h9 hd
  by_cases hlt : t < z
  · have := Nat.le_of_dvd (show 0 < z - t by omega) hc
    omega
  omega

theorem separate {z h : Nat} (hz : z < 31 + 9*2^h)
    (h36 : z%36 = 31) (hh : z%2^h = 31%2^h) : z = 31 := by
  have := residue_le hz h36 hh
  omega

theorem upper {m h t N U : Nat} (ht : t < 9*2^h) (hu : U < t + 9*2^h)
    {b : Nat → Nat} (he : enough m b h) : Decides m b t N U := by
  refine ⟨fun a => ∃ ys : Data, observations m b ys = a ∧ ones ys = t, ?_⟩
  intro xs _ hx
  constructor
  · rintro ⟨ys,ha,hy⟩
    have h36 : ones xs%36 = t%36 := by
      have hh := congrArg Prod.fst ha
      change ones ys % 36 = ones xs % 36 at hh
      rw [hy] at hh
      exact hh.symm
    have hs (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ m) :
        sumAt 2 i xs % 2^b i = sumAt 2 i ys % 2^b i := by
      rw [binary, binary]
      have h1 := congrFun (congrArg Prod.snd ha.symm) ⟨i-1,by omega⟩
      simp only [observations, Nat.sub_add_cancel hi] at h1
      exact h1
    have hz := recovery (by decide : 2 ≤ 2) m b h he xs ys hs
    rw [hy] at hz
    exact Nat.le_antisymm (residue_le (Nat.lt_of_le_of_lt hx hu) h36 hz)
      (residue_le (by omega) h36.symm hz.symm)
  · exact fun hy => ⟨xs,rfl,hy⟩

theorem general_iff (m : Nat) (b : Nat → Nat) (h t N U : Nat)
    (hh : 3 ≤ h) (ht : t < 9*2^h) (hn : t + 12*2^(h-1) ≤ N)
    (hl : t + 9*2^(h-1) ≤ U) (hu : U < t + 9*2^h) :
    Decides m b t N U ↔ enough m b h := by
  refine ⟨?_, upper ht hu⟩
  rintro ⟨read,hr⟩
  apply Classical.byContradiction
  intro hf
  obtain ⟨xs,ys,sx,sy,ox,oy,hm⟩ := PrecisionPair.general m b h t N hf hn
  have hs : observations m b xs = observations m b ys := by
    apply Prod.ext
    · have hd : 36 ∣ 9*2^(h-1) :=
        Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 2 (show 2 ≤ h-1 by omega))
      simp only [observations, ox, oy]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    · funext i
      exact hm (i.val+1) (by omega) (by omega)
  have hx := (hr xs sx (by omega)).mpr ox
  rw [hs] at hx
  have hy := (hr ys sy (by omega)).mp hx
  have hd := Nat.two_pow_pos (h-1)
  omega

theorem decision_iff (b : Nat → Nat) (h U : Nat) (hh : h = 24 ∨ h = 25)
    (hl : 31 + 9*2^(h-1) ≤ U) (hu : U < 31 + 9*2^h) :
    Determines b U ↔ enough 7 b h := by
  exact general_iff 7 b h 31 203273679 U (by omega)
    (by rcases hh with rfl|rfl <;> decide)
    (by rcases hh with rfl|rfl <;> decide) hl hu

theorem optimal25 (U : Nat) (hl : 31 + 9*2^24 ≤ U) (hu : U < 31 + 9*2^25) :
    (∃ b, Determines b U ∧ bits b = 105) ∧
    (∀ b, Determines b U → 105 ≤ bits b) ∧
    (∀ b, Determines b U ∧ bits b = 105 ↔
      [b 1,b 2,b 3,b 4,b 5,b 6,b 7] = [0,0,15,19,22,24,25]) := by
  have hc (b : Nat → Nat) := decision_iff b 25 U (by decide) hl hu
  simp only [hc]
  exact ⟨minimum25, fun _ he => lower25 he, equality25⟩

theorem optimal24 (U : Nat) (hl : 31 + 9*2^23 ≤ U) (hu : U < 31 + 9*2^24) :
    (∃ b, Determines b U ∧ bits b = 96) ∧
    (∀ b, Determines b U → 96 ≤ bits b) ∧
    (∀ b, Determines b U ∧ bits b = 96 ↔
      [b 1,b 2,b 3,b 4,b 5,b 6,b 7] = [0,10,0,18,21,23,24]) := by
  have hc (b : Nat → Nat) := decision_iff b 24 U (by decide) hl hu
  simp only [hc]
  exact ⟨minimum24, fun _ he => lower24 he, equality24⟩

#print axioms general_iff
#print axioms separate
#print axioms decision_iff
#print axioms optimal25
#print axioms optimal24
end PrecisionDecision
