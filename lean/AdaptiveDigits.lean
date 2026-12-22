import PrecisionMinimum
import PrecisionDecision

/-!
# Adaptive reading of low binary digits

One request may specify the lengths of all m prefixes. At each
order only the largest length ever requested is charged. This includes
the strategy of buying one more digit at a time. The tree can depend
on the residue modulo 36 before it makes the first request.
-/

namespace AdaptiveDigits
open PowerMoments PowerSamples PrecisionDecision
open PrecisionMinimum hiding allocation

variable {m : Nat}

/-- The lengths are indexed by orders 1 through m. -/
def digits (m : Nat) (b : Nat → Nat) (xs : Data) : Fin m → Nat :=
  fun i => moment xs (i.val+1) % 2^(b (i.val+1))

inductive Tree (m : Nat) where
  | leaf (value : Prop)
  | ask (b : Nat → Nat) (next : (Fin m → Nat) → Tree m)

def allocation : Tree m → Data → Nat → Nat
  | .leaf _, _, _ => 0
  | .ask b next, xs, i => max (b i) (allocation (next (digits m b xs)) xs i)

def answer : Tree m → Data → Prop
  | .leaf value, _ => value
  | .ask b next, xs => answer (next (digits m b xs)) xs

/-- Agreement at the final precisions suffices to follow the same path. -/
theorem follow (s : Tree m) (xs ys : Data)
    (h : ∀ i, 1 ≤ i → i ≤ m →
      moment xs i % 2^(allocation s xs i) = moment ys i % 2^(allocation s xs i)) :
    answer s xs = answer s ys := by
  induction s with
  | leaf _ => rfl
  | ask b next ih =>
    have reduce (i : Nat) (hi : 1 ≤ i) (hu : i ≤ m) (k : Nat)
        (hk : k ≤ max (b i) (allocation (next (digits m b xs)) xs i)) :
        moment xs i % 2^k = moment ys i % 2^k := by
      have hd := Nat.pow_dvd_pow 2 hk
      specialize h i hi hu
      rw [allocation] at h
      rw [← Nat.mod_mod_of_dvd (moment xs i) hd, ← Nat.mod_mod_of_dvd (moment ys i) hd,h]
    have eq : digits m b xs = digits m b ys := by
      funext i
      exact reduce (i.val+1) (by omega) (by omega) _ (Nat.le_max_left _ _)
    rw [answer,answer,← eq]
    exact ih _ (fun i hi hu => reduce i hi hu _ (Nat.le_max_right _ _))

def Correct (s : Nat → Tree m) (t N U : Nat) : Prop :=
  ∀ xs : Data, moment xs 0 = N → ones xs ≤ U →
     (answer (s (ones xs % 36)) xs ↔ ones xs = t)

def Budget (m t N U B : Nat) : Prop :=
  ∃ s : Nat → Tree m, Correct s t N U ∧ ∀ xs : Data, moment xs 0 = N →
    ones xs ≤ U → cost m (allocation (s (ones xs % 36)) xs) ≤ B

/-- The input is chosen before the strategy. -/
theorem necessary (m h t N U : Nat) (hh : 3 ≤ h)
    (hn : t + 12*2^(h-1) ≤ N) (hl : t + 9*2^(h-1) ≤ U) :
    ∃ F : Data, moment F 0 = N ∧ ones F = t ∧ ∀ s : Nat → Tree m,
      Correct s t N U → enough m (allocation (s (t%36)) F) h := by
  obtain ⟨F,hF,ht,hp⟩ := PrecisionPair.common m h t N hn
  refine ⟨F,hF,ht,?_⟩
  intro s hs
  apply Classical.byContradiction
  intro hf
  obtain ⟨ys,hy,ho,ha⟩ := hp _ hf
  have hx := (hs F hF (by omega)).mpr ht
  have hr : ones ys % 36 = t % 36 := by
    have hd : 36 ∣ 9*2^(h-1) :=
      Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 2 (show 2 ≤ h-1 by omega))
    rw [ho,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
  rw [ht,follow _ _ _ ha,← hr] at hx
  have hy' := (hs ys hy (by omega)).mp hx
  have := Nat.two_pow_pos (h-1)
  omega

private theorem one_request {b : Nat → Nat} {t N U B : Nat}
    (hd : Decides m b t N U) (hc : cost m b ≤ B) : Budget m t N U B := by
  obtain ⟨read,hr⟩ := hd
  refine ⟨fun r => .ask b (fun d => .leaf (read (r,d))), ?_, ?_⟩
  · intro xs hx hu
    exact hr xs hx hu
  · intro xs _ _
    apply Nat.le_trans _ hc
    exact cost_mono (fun i _ _ => by simp [allocation])

theorem optimal_budget (m h t N U B : Nat) (hh : 3 ≤ h) (ht : t < 9*2^h)
    (hn : t + 12*2^(h-1) ≤ N) (hl : t + 9*2^(h-1) ≤ U) (hu : U < t + 9*2^h) :
    Budget m t N U B ↔ h ≤ triangle m ∧ PrecisionMinimum.minimum m h ≤ B := by
  constructor
  · rintro ⟨s,hs,hc⟩
    obtain ⟨F,hF,h0,hp⟩ := necessary m h t N U hh hn hl
    have he := hp s hs
    have := hc F hF (by omega)
    rw [h0] at this
    exact ⟨feasible he,Nat.le_trans (lower he) this⟩
  · rintro ⟨hfeas,hcost⟩
    obtain ⟨b,he,hb⟩ := attained hfeas
    exact one_request (upper ht hu he) (by omega)

theorem minimum_25 (U B : Nat) (hl : 31 + 9*2^24 ≤ U) (hu : U < 31 + 9*2^25) :
    Budget 7 31 203273679 U B ↔ 105 ≤ B := by
  rw [optimal_budget 7 25 31 203273679 U B (by decide) (by decide) (by decide) hl hu]
  exact and_iff_right (by decide)

theorem minimum_24 (U B : Nat) (hl : 31 + 9*2^23 ≤ U) (hu : U < 31 + 9*2^24) :
    Budget 7 31 203273679 U B ↔ 96 ≤ B := by
  rw [optimal_budget 7 24 31 203273679 U B (by decide) (by decide) (by decide) hl hu]
  exact and_iff_right (by decide)

#print axioms follow
#print axioms necessary
#print axioms optimal_budget
#print axioms minimum_25
#print axioms minimum_24
end AdaptiveDigits
