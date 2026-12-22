import BalancedResidue

/-!
# All admissible common moduli

The largest alphabet has at most M nonzero symbols. Each block is
decoded separately. For fixed P and E the criterion below tests
every such block of reciprocal weight at most one half at once.

The least single working modulus need not be the first modulus
beyond which every choice works. The latter is BalancedResidue.cutoff.
-/
namespace BalancedResidue

/-- Largest integer r in [2,M] that does not divide P. Zero means
that P is a multiple of every possible alphabet size minus one. -/
def largestMiss (P : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if 2 ≤ m+1 ∧ ¬(m+1) ∣ P then m+1 else largestMiss P m

private theorem largestMiss_spec (P M : Nat) :
    largestMiss P M ≤ M ∧
    (largestMiss P M = 0 ∨ (2 ≤ largestMiss P M ∧ ¬largestMiss P M ∣ P)) ∧
    ∀ r, 2 ≤ r → r ≤ M → ¬r ∣ P → r ≤ largestMiss P M := by
  induction M with
  | zero => simp [largestMiss]; omega
  | succ m ih =>
    rw [largestMiss]
    split
    · next h => exact ⟨Nat.le_refl _,Or.inr h,fun _ _ hr _ => hr⟩
    · next h =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro r hr hm hd
      have hne : r ≠ m+1 := fun he => h (he ▸ And.intro hr hd)
      exact ih.2.2 r hr (by omega) hd

private theorem spread_weight {P L M : Nat} {rs : List Nat}
    (hv : ∀ r ∈ rs, 2 ≤ r ∧ r ≤ M ∧ r ∣ L) :
    spread P rs * L ≤ largestMiss P M * weight L rs := by
  induction rs with
  | nil => simp [spread,weight]
  | cons r rs ih =>
    specialize ih (fun t ht => hv t (by simp [ht]))
    obtain ⟨hr,hm,hd⟩ := hv r (by simp)
    rw [spread,weight,Nat.add_mul,Nat.mul_add]
    apply Nat.add_le_add _ ih
    unfold extra
    split
    · simp
    · next h =>
      have hu := (largestMiss_spec P M).2.2 r hr hm
        (fun hdiv => h (Nat.mod_eq_zero_of_dvd hdiv))
      have := Nat.mul_le_mul_right (L/r) hu
      rw [Nat.mul_div_cancel' hd] at this
      simpa using this

private theorem weight_erase {m : Nat} {rs : List Nat} (hm : m ∈ rs) (L : Nat) :
    weight L rs = L/m + weight L (rs.erase m) := by
  induction rs with
  | nil => simp at hm
  | cons r rs ih =>
    by_cases he : r = m
    · subst r; simp [weight]
    · have h := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))
      rw [List.erase_cons_tail (show ¬(r == m) by simp [he])]
      simp only [weight]
      omega

/-- The largest possible spread after one occurrence of M is removed. -/
def remainingSpread (P M : Nat) := largestMiss P M * (M-2) / (2*M)

private theorem bound_full {P M L : Nat} {rs : List Nat} (h : Block L M rs)
    (hm : M ∈ rs) :
    spread P rs ≤ extra P M + remainingSpread P M := by
  obtain ⟨hm2,_,hd⟩ := h.entry M hm
  have hpos : 0 < M := by omega
  have ht := spread_weight (P := P) (M := M) (L := L) (rs := rs.erase M)
    (fun r hr => h.entry r (List.mem_of_mem_erase hr))
  have hw := h.cap
  rw [weight_erase hm L] at hw
  have hu : 2*M*weight L (rs.erase M) ≤ (M-2)*L := by
    have hi := Nat.mul_le_mul_left M hw
    rw [Nat.mul_left_comm M 2, Nat.mul_add M, Nat.mul_div_cancel' hd] at hi
    rw [Nat.mul_assoc,Nat.sub_mul]
    omega
  rw [(sums_erase hm P).2.2]
  apply Nat.add_le_add_left
  unfold remainingSpread
  apply (Nat.le_div_iff_mul_le (show 0 < 2*M by omega)).mpr
  apply Nat.le_of_mul_le_mul_right _ h.denominator
  calc
    _ = (2*M)*(spread P (rs.erase M)*L) := by ac_rfl
    _ ≤ 2*M*(largestMiss P M * weight L (rs.erase M)) := Nat.mul_le_mul_left _ ht
    _ = largestMiss P M * (2*M*weight L (rs.erase M)) := by ac_rfl
    _ ≤ largestMiss P M * ((M-2)*L) := Nat.mul_le_mul_left _ hu
    _ = _ := by ac_rfl

private theorem bound_any {P M L : Nat} {rs : List Nat} (hm : 2 ≤ M) (h : Block L M rs) :
    spread P rs ≤ remainingSpread P M + 1 := by
  have hb := Nat.mul_le_mul_left 2 (spread_weight (P := P) h.entry)
  have hc := Nat.mul_le_mul_left (largestMiss P M) h.cap
  rw [Nat.mul_left_comm (largestMiss P M) 2] at hc
  have hs : 2*spread P rs ≤ largestMiss P M :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc]; omega) h.denominator
  have hmul := Nat.mul_le_mul_right M hs
  have ht := (largestMiss_spec P M).1
  have hd : (spread P rs - 1) * (2*M) ≤ largestMiss P M * (M-2) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub]
    rw [Nat.mul_comm 2, Nat.mul_assoc] at hmul
    rw [Nat.mul_comm (largestMiss P M) 2]
    omega
  have := (Nat.le_div_iff_mul_le (show 0 < 2*M by omega)).mpr hd
  unfold remainingSpread
  omega

private theorem realized (P M : Nat) (hm : 2 ≤ M) :
    ∃ L rs, Block L M rs ∧ M ∈ rs ∧ spread P rs = extra P M + remainingSpread P M := by
  let t := largestMiss P M
  let n := remainingSpread P M
  obtain ⟨ht,hkind,_⟩ := largestMiss_spec P M
  rcases hkind with he|⟨hp,hd⟩
  · refine ⟨M,[M],⟨by omega,?_,?_⟩,by simp,?_⟩
    · intro r hr
      simp at hr
      subst r
      exact ⟨hm,Nat.le_refl _,Nat.dvd_refl _⟩
    · simp [weight,Nat.div_self (show 0 < M by omega),hm]
    · simp [remainingSpread,he,spread]
  · have htp : 0 < t := by unfold t; omega
    have hm' : 0 < M := by omega
    refine ⟨M*t,M::List.replicate n t,⟨Nat.mul_pos hm' htp,?_,?_⟩,by simp,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · subst r
        exact ⟨hm,Nat.le_refl _,Nat.dvd_mul_right _ _⟩
      · have h' := (List.mem_replicate.mp h).2
        subst r
        exact ⟨hp,ht,Nat.dvd_mul_left _ _⟩
    · have hw (k : Nat) : weight (M*t) (List.replicate k t) = k*M := by
        induction k with
        | zero => simp [weight]
        | succ k ih =>
          rw [List.replicate_succ,weight,Nat.mul_div_cancel _ htp,ih,Nat.succ_mul]
          omega
      rw [weight,Nat.mul_div_cancel_left _ hm',hw]
      have hn : n*(2*M) ≤ t*(M-2) := Nat.div_mul_le_self _ _
      rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc, Nat.mul_sub] at hn
      rw [Nat.mul_comm t 2] at hn
      rw [Nat.mul_comm M t]
      have htwo := Nat.mul_le_mul_left t hm
      rw [Nat.mul_comm t 2] at htwo
      omega
    · rw [spread,equal_spread hd]

/-- A single arithmetic inequality characterizes all working moduli.
The two terms after 2E give respectively the maximum number of
nondivisors in the remaining slots and the contribution at M. -/
theorem universal_iff {M P E : Nat} (hm : 2 ≤ M) :
    universal P E M ↔ M*(2*E + remainingSpread P M + extra P M) < P := by
  constructor
  · intro h
    obtain ⟨L,rs,hb,hm',hs⟩ := realized P M hm
    have he := (block_criterion hb hm').mp (h L rs hb)
    rw [hs] at he
    rw [show 2*E + remainingSpread P M + extra P M =
      extra P M + remainingSpread P M + 2*E by omega]
    exact he
  · intro h L rs hb
    by_cases he : rs = []
    · subst rs
      exact empty_decodes _ _
    obtain ⟨m,hmem,hmax⟩ := largest he
    apply (block_criterion (local_block hb hmax) hmem).mpr
    by_cases h' : m = M
    · subst m
      have hs := bound_full (P := P) hb hmem
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h
    · have hlt : m < M := by have := (hb.entry m hmem).2.1; omega
      have hs := bound_any (P := P) hm hb
      have hmax' : M*(remainingSpread P M+1+2*E) ≤ P := by
        unfold extra at h
        split at h
        · next hd =>
          obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hd
          conv at h => rhs; rw [hk]
          have hh := Nat.lt_of_mul_lt_mul_left h
          exact Nat.le_trans (Nat.mul_le_mul_left M
            (show remainingSpread P M + 1 + 2*E ≤ k by omega)) (Nat.le_of_eq hk.symm)
        · rw [show remainingSpread P M+1+2*E = 2*E+remainingSpread P M+1 by omega]
          exact Nat.le_of_lt h
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m
        (show spread P rs + 2*E ≤ remainingSpread P M+1+2*E by omega))
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega)) hmax'

#print axioms universal_iff


theorem universal_nonmultiple {M P E : Nat} (hm : 2 ≤ M) (hd : ¬M ∣ P) :
    universal P E M ↔ M * (M/2+2*E) < P := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun he =>
      equal_failure hm hd he (h M _ (equal_block hm (Nat.le_refl M))))
  · intro hp L rs h
    exact common h (Nat.le_of_lt hp)

theorem universal_multiple {M P E : Nat} (hm : 2 ≤ M) (hd : M ∣ P) :
    universal P E M ↔ 4*M*E + largestMiss P M*(M-2) < 2*P := by
  rw [universal_iff hm, extra, if_pos (Nat.mod_eq_zero_of_dvd hd), Nat.add_zero]
  let N := remainingSpread P M
  have hlo : N * (2*M) ≤ largestMiss P M*(M-2) := Nat.div_mul_le_self _ _
  have hhi : largestMiss P M*(M-2) < (N+1)*(2*M) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*M)).mp (Nat.lt_succ_self N)
  have hscale (k : Nat) : 2*(M*(2*E+k)) = 4*M*E+k*(2*M) := by grind
  constructor
  · intro h
    have hv : M*(2*E+(N+1)) ≤ P := by
      obtain ⟨k,hk⟩ := hd
      change M*(2*E+N) < P at h
      conv at h => rhs; rw [hk]
      have hh := Nat.lt_of_mul_lt_mul_left h
      exact Nat.le_trans (Nat.mul_le_mul_left M
        (show 2*E+(N+1) ≤ k by omega)) (Nat.le_of_eq hk.symm)
    have he := Nat.mul_le_mul_left 2 hv
    rw [hscale] at he
    omega
  · intro h
    have he : 2*(M*(2*E+N)) < 2*P := by rw [hscale]; omega
    exact Nat.lt_of_mul_lt_mul_left he

/-- The least positive modulus that works for every block in the
absence of errors. The maximum with 1 covers the case M = 2. -/
def leastModulus (M : Nat) := M * max 1 ((M-1)/2)

theorem least_works {M : Nat} (hm : 2 ≤ M) :
    0 < leastModulus M ∧ universal (leastModulus M) 0 M := by
  let K := max 1 ((M-1)/2)
  have hk : M-2 ≤ 2*K := by unfold K; omega
  have hk' : 0 < K := by unfold K; omega
  have hd : M ∣ leastModulus M := Nat.dvd_mul_right M K
  have ht : largestMiss (leastModulus M) M < M := by
    obtain ⟨h,he,_⟩ := largestMiss_spec (leastModulus M) M
    rcases he with he|⟨_,hnd⟩
    · omega
    · have hne : largestMiss (leastModulus M) M ≠ M := fun e => hnd (e.symm ▸ hd)
      omega
  refine ⟨Nat.mul_pos (by omega : 0 < M) hk', (universal_multiple hm hd).mpr ?_⟩
  rw [Nat.mul_zero, Nat.zero_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hk)
    (by rw [show 2*leastModulus M = M*(2*K) by change 2*(M*K) = _; ac_rfl]
        exact Nat.mul_lt_mul_of_pos_right ht (by omega))

theorem least_bound {P M : Nat} (hm : 2 ≤ M) (hp : 0 < P)
    (h : universal P 0 M) : leastModulus M ≤ P := by
  let K := max 1 ((M-1)/2)
  have hk : K ≤ M/2 := by unfold K; omega
  change M*K ≤ P
  apply Nat.le_of_not_gt
  intro hsmall
  have hd : M ∣ P := by
    apply Classical.byContradiction
    intro hn
    have := (universal_nonmultiple hm hn).mp h
    rw [Nat.mul_zero,Nat.add_zero] at this
    have := Nat.mul_le_mul_left M hk
    omega
  obtain ⟨k,hk'⟩ := hd
  rw [hk'] at hsmall
  have hlt := Nat.lt_of_mul_lt_mul_left hsmall
  have hkpos : 0 < k := by
    by_cases he : k = 0
    · simp [he] at hk'
      omega
    · omega
  have hk2 : K = (M-1)/2 := by unfold K at *; omega
  have hsub : 2 ≤ M-1 := by omega
  have hadd : P = (M-1)*k + k := by
    rw [← Nat.succ_mul, show (M-1).succ = M by omega, hk']
  have hu : P ≤ (M-1)*((M-1)/2+2*0) := by
    have hupper := Nat.mul_le_mul_left (M-1) (show k+1 ≤ (M-1)/2+2*0 by omega)
    rw [Nat.mul_add _ k, Nat.mul_one] at hupper
    omega
  have hnd : ¬ (M-1) ∣ P := by
    intro hd'
    have he : M-1 ∣ k := by
      have hd'' := Nat.dvd_sub hd' (Nat.dvd_mul_right (M-1) k)
      rwa [hadd, Nat.add_sub_cancel_left] at hd''
    have := Nat.le_of_dvd hkpos he
    omega
  exact equal_failure hsub hnd hu (h (M-1) _ (equal_block hsub (by omega)))

#print axioms universal_nonmultiple
#print axioms universal_multiple
#print axioms least_works
#print axioms least_bound
end BalancedResidue

