import PrimeArithmetic

/-! The finite arithmetic in the integral comparison for diagonal tables,
Lemma 4.1. The input is a list of denominators, so different terms with the
same denominator are counted with their full multiplicity.

The first argument partitions the terms outside the chosen groups. Given
a common denominator U and its 2-part P, fewer than P terms are discarded
and the retained sum can be written with odd denominator U / P.

The second argument constructs the deletion coefficients in (4.2),
then chooses the numerator in the prescribed congruence class.
The last two theorems give the coefficient parities for Theorem 4.2.
The scale in parity_power uses just the exponent of two in the subset
size once the denominators have been fixed. -/

namespace Balance

open PrimeArithmetic

private theorem length_le_of_inclusion {s t : List Nat}
    (hs : s.Nodup) (h : ∀ x ∈ s, x ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (h x (by simp))
    rw [List.nodup_cons] at hs
    have inc : ∀ y ∈ xs, y ∈ a ++ b := by
      intro y hy
      have h' := h y (List.mem_cons.mpr (.inr hy))
      rw [List.mem_append, List.mem_cons] at h'
      rcases h' with ha | rfl | hb
      · exact List.mem_append.mpr (.inl ha)
      · exact (hs.1 hy).elim
      · exact List.mem_append.mpr (.inr hb)
    have bound := ih hs.2 inc
    simp only [List.length_cons, List.length_append] at bound ⊢
    omega

private theorem residue_bound {s : List Nat} {p : Nat}
    (hn : s.Nodup) (h : ∀ x ∈ s, x < p) : s.length ≤ p := by
  have bound := length_le_of_inclusion (t := List.range p) hn
    (fun x hx => List.mem_range.mpr (h x hx))
  simpa using bound

/-! A repeated suffix sum gives a nonempty intervening block. -/

private def residues (w : Nat → Nat) (p : Nat) : List Nat → List Nat
  | [] => [0]
  | x :: t => ((x :: t).map w).sum % p :: residues w p t

private theorem residues_length (w : Nat → Nat) (p : Nat) (xs : List Nat) :
    (residues w p xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [residues, ih]

private theorem residue_suffix (w : Nat → Nat) (p : Nat) (xs : List Nat)
    (a : Nat) (ha : a ∈ residues w p xs) :
    ∃ u v, xs = u ++ v ∧ a = (v.map w).sum % p := by
  induction xs with
  | nil =>
    simp [residues] at ha
    exact ⟨[], [], rfl, by simp [ha]⟩
  | cons x t ih =>
    rw [residues, List.mem_cons] at ha
    rcases ha with h | h
    · exact ⟨[], x :: t, rfl, h⟩
    obtain ⟨u,v,rfl,hv⟩ := ih h
    exact ⟨x :: u, v, rfl, hv⟩

private theorem repeated (w : Nat → Nat) (p : Nat) (xs : List Nat)
    (h : ¬(residues w p xs).Nodup) :
    ∃ a b c : List Nat, xs = a ++ b ++ c ∧ 0 < b.length ∧ p ∣ (b.map w).sum := by
  induction xs with
  | nil => simp [residues] at h
  | cons x t ih =>
    rw [residues, List.nodup_cons] at h
    by_cases hm : ((x :: t).map w).sum % p ∈ residues w p t
    · obtain ⟨a,b,rfl,he⟩ := residue_suffix w p t _ hm
      refine ⟨[], x :: a, b, rfl, by simp, ?_⟩
      change (((x :: a) ++ b).map w).sum % p = _ at he
      rw [List.map_append, List.sum_append] at he
      have hd := dvd_sub_of_mod_eq he.symm
      rwa [Nat.add_sub_cancel] at hd
    obtain ⟨a,b,c,rfl,hb,hd⟩ := ih (fun hn => h ⟨hm, hn⟩)
    exact ⟨x :: a, b, c, rfl, hb, hd⟩

theorem zeroBlock (w : Nat → Nat) {p : Nat} (hp : 0 < p)
    (xs : List Nat) (h : p ≤ xs.length) :
    ∃ a b c : List Nat, xs = a ++ b ++ c ∧ 0 < b.length ∧ p ∣ (b.map w).sum := by
  apply repeated
  intro hn
  have small : ∀ x ∈ residues w p xs, x < p := by
    intro x hx
    obtain ⟨_,_,_,rfl⟩ := residue_suffix w p xs x hx
    exact Nat.mod_lt _ hp
  have bound := residue_bound hn small
  rw [residues_length] at bound
  omega

theorem retainBlocks (w : Nat → Nat) {p : Nat} (hp : 0 < p) (xs : List Nat) :
    ∃ keep drop : List Nat, xs.Perm (keep ++ drop) ∧ drop.length < p ∧
      p ∣ (keep.map w).sum := by
  induction xs with
  | nil => exact ⟨[], [], .nil, hp, Nat.dvd_zero _⟩
  | cons x t ih =>
    obtain ⟨keep,drop,hperm,hbound,hd⟩ := ih
    have hnew := List.perm_cons_append_cons x hperm
    by_cases ht : (x :: drop).length < p
    · exact ⟨keep, x :: drop, hnew, ht, hd⟩
    obtain ⟨a,b,c,he,hb,hd'⟩ := zeroBlock w hp (x :: drop) (by omega)
    refine ⟨keep ++ b, a ++ c, ?_, ?_, ?_⟩
    · rw [he, List.append_assoc a] at hnew
      rw [List.append_assoc keep]
      exact hnew.trans ((List.perm_append_comm_assoc a b c).append_left keep)
    · have hl := congrArg List.length he
      simp only [List.length_cons, List.length_append] at hl ⊢
      omega
    · rw [List.map_append, List.sum_append]
      exact Nat.dvd_add hd hd'

/-- The input equality U = P * B has B odd. The output equality is the
identity of the retained reciprocal sum with A / B, cleared of denominators. -/
theorem oddDenominator {U P B : Nat} (hU : U = P * B) (hp : 0 < P)
    (hb : B % 2 = 1) (ms : List Nat) (hm : ∀ m ∈ ms, 0 < m ∧ m ∣ U) :
    ∃ keep drop : List Nat, ∃ A : Nat, ms.Perm (keep ++ drop) ∧ drop.length < P ∧
      B % 2 = 1 ∧ (∀ m ∈ keep, 0 < m ∧ m ∣ U) ∧
      B * (keep.map (fun m => U / m)).sum = A * U := by
  obtain ⟨keep,drop,hperm,hbound,c,he⟩ :=
    retainBlocks (fun m => U / m) hp ms
  refine ⟨keep, drop, c, hperm, hbound, hb, ?_, ?_⟩
  · exact fun m h => hm m (hperm.symm.subset (List.mem_append.mpr (.inl h)))
  · rw [he, hU]
    ac_rfl

#print axioms zeroBlock
#print axioms retainBlocks
#print axioms oddDenominator

/-! Solving one congruence inside an interval of complete residues. -/

private theorem distinctRange (p : Nat) : (List.range p).Nodup := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range, List.mem_singleton] at ha hb
    omega

private theorem modSolution {p a : Nat} (hp : 0 < p) (hc : p.Coprime a)
    (base b : Nat) : ∃ e, e < p ∧ (base+e)*a % p = b % p := by
  let f := fun i => (base+i)*a % p
  have hn : ((List.range p).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (distinctRange p))
    intro i j hi hj hij he
    rw [List.mem_range] at hi hj
    have eq := cancelMod hc he
    rcases Nat.lt_or_ge i j with il | il
    · have bound := Nat.le_of_dvd (show 0 < base+j-(base+i) by omega)
        (dvd_sub_of_mod_eq eq)
      omega
    · have bound := Nat.le_of_dvd (show 0 < base+i-(base+j) by omega)
        (dvd_sub_of_mod_eq eq.symm)
      omega
  have hm : b % p ∈ (List.range p).map f := by
    apply Decidable.byContradiction
    intro h
    have hsmall : ∀ x ∈ b % p :: (List.range p).map f, x < p := by
      intro x hx
      rw [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨i,_,rfl⟩ <;> exact Nat.mod_lt _ hp
    have bound := residue_bound (List.nodup_cons.mpr ⟨h,hn⟩) hsmall
    simp at bound
    omega
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
  exact ⟨i, List.mem_range.mp hi, he⟩

/-! The leading denominator is m₁. The others occur in reverse order,
so the recursion starts at the last step of the lcm chain. -/

def denominator (m₁ : Nat) (ms : List Nat) : Nat :=
  ms.foldr Nat.lcm m₁

private theorem den_pos {m₁ : Nat} (h : 0 < m₁) (ms : List Nat)
    (hm : ∀ m ∈ ms, 0 < m) : 0 < denominator m₁ ms := by
  induction ms with
  | nil => exact h
  | cons m t ih =>
    exact Nat.lcm_pos (hm m (by simp)) (ih (fun n hn => hm n (by simp [hn])))

private theorem base_dvd (m₁ : Nat) (ms : List Nat) : m₁ ∣ denominator m₁ ms := by
  induction ms with
  | nil => exact Nat.dvd_refl _
  | cons m t ih => exact Nat.dvd_trans ih (Nat.dvd_lcm_right m _)

private theorem chain {a b c : Nat} (ha : 0 < a) (hab : a ∣ b) (hbc : b ∣ c) :
    c / a = c / b * (b / a) := by
  apply Nat.eq_of_mul_eq_mul_right ha
  rw [Nat.div_mul_cancel (Nat.dvd_trans hab hbc), Nat.mul_assoc,
      Nat.div_mul_cancel hab, Nat.div_mul_cancel hbc]

private theorem reduce {m d D z : Nat} (hm : 0 < m) (hd : 0 < d)
    (hD : 0 < D) (hl : Nat.lcm m d ∣ D) (hz : D / Nat.lcm m d ∣ z) :
    ∃ e, e < m ∧ e*(D/m) < D ∧ D/d ∣ z - e*(D/m) := by
  have hq : Nat.lcm m d / d = m / Nat.gcd m d := by
    apply Nat.div_eq_of_eq_mul_right hd
    rw [← Nat.mul_div_assoc d (Nat.gcd_dvd_left m d), Nat.mul_comm d, Nat.lcm_eq_mul_div]
  have ha : Nat.lcm m d / m = d / Nat.gcd m d := by
    apply Nat.div_eq_of_eq_mul_right hm
    rw [← Nat.mul_div_assoc m (Nat.gcd_dvd_right m d), Nat.lcm_eq_mul_div]
  have hp : 0 < Nat.lcm m d / d := Nat.div_pos (Nat.le_lcm_right _ hm) hd
  have hc : Nat.Coprime (Nat.lcm m d / d) (Nat.lcm m d / m) := by
    rw [hq, ha]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hm)
  obtain ⟨j,hj⟩ := hz
  obtain ⟨e,he,hres⟩ := modSolution hp hc 0 j
  rw [Nat.zero_add] at hres
  have em : e < m := Nat.lt_of_lt_of_le he (by rw [hq]; exact Nat.div_le_self ..)
  have hmD := Nat.dvd_trans (Nat.dvd_lcm_left m d) hl
  have heD := Nat.mul_lt_mul_of_pos_right em (Nat.div_pos (Nat.le_of_dvd hD hmD) hm)
  rw [Nat.mul_div_cancel' hmD] at heD
  refine ⟨e, em, heD, ?_⟩
  rw [chain hd (Nat.dvd_lcm_right m d) hl, hj,
      chain hm (Nat.dvd_lcm_left m d) hl, Nat.mul_left_comm e, ← Nat.mul_sub]
  exact Nat.mul_dvd_mul_left _ (dvd_sub_of_mod_eq hres)

/-- An explicit coefficient e < m in each tail group. The two indices
are the numerator on denominator D and the total number of terms deleted. -/
inductive Correction (D : Nat) : List Nat → Nat → Nat → Prop
  | nil : Correction D [] 0 0
  | step {m e z k : Nat} {ms : List Nat} (he : e < m)
      (rest : Correction D ms z k) :
      Correction D (m :: ms) (e * (D / m) + z) (e + k)

private theorem representAux {m₁ : Nat} (h₁ : 0 < m₁) (ms : List Nat)
    (hm : ∀ m ∈ ms, 0 < m) {D z : Nat} (hD : 0 < D)
    (hd : denominator m₁ ms ∣ D) (hz : D / denominator m₁ ms ∣ z)
    (hlo : ms.length * D ≤ z) :
    ∃ e u k, Correction D ms u k ∧ z = e * (D / m₁) + u := by
  induction ms generalizing z with
  | nil =>
    change D / m₁ ∣ z at hz
    obtain ⟨e,he⟩ := hz
    exact ⟨e,0,0,.nil,by rw [he, Nat.add_zero, Nat.mul_comm]⟩
  | cons m t ih =>
    have ht : ∀ n ∈ t, 0 < n := fun n hn => hm n (by simp [hn])
    obtain ⟨e,he,heD,hnew⟩ := reduce (hm m (by simp)) (den_pos h₁ t ht) hD hd hz
    rw [List.length_cons, Nat.succ_mul] at hlo
    have htD := Nat.dvd_trans (Nat.dvd_lcm_right m (denominator m₁ t)) hd
    obtain ⟨a,u,k,hc,heq⟩ := ih ht htD hnew (by omega)
    exact ⟨a, _, _, .step he hc, by omega⟩

theorem Correction.count {D u k M : Nat} {ms : List Nat}
    (h : Correction D ms u k) (hm : ∀ m ∈ ms, m ≤ M) :
    k ≤ ms.length * M := by
  induction h with
  | nil => simp
  | @step m e z k ms he _ ih =>
    have h₁ := hm m (by simp)
    have h₂ := ih (fun n hn => hm n (by simp [hn]))
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Formula (4.2). The first coefficient is allowed to be larger than the
others. Both its bound and the identity are conclusions. -/
theorem represent {m₁ : Nat} (h₁ : 0 < m₁) (ms : List Nat)
    (hm : ∀ m ∈ ms, 0 < m) {D z : Nat} (hd : D = denominator m₁ ms)
    (hlo : (ms.length+1) * D ≤ z) (hhi : z ≤ (ms.length+2) * D) :
    ∃ e u k, Correction D ms u k ∧ e ≤ (ms.length+2) * m₁ ∧
      z = e * (D / m₁) + u := by
  subst D
  have hD := den_pos h₁ ms hm
  have hz : denominator m₁ ms / denominator m₁ ms ∣ z := by
    rw [Nat.div_self hD]
    exact Nat.one_dvd _
  rw [Nat.succ_mul] at hlo
  obtain ⟨e,u,k,hc,he⟩ := representAux h₁ ms hm hD (Nat.dvd_refl _) hz (by omega)
  refine ⟨e, u, k, hc, ?_, he⟩
  have hb := base_dvd m₁ ms
  apply Nat.le_of_mul_le_mul_right _ (Nat.div_pos (Nat.le_of_dvd hD hb) h₁)
  rw [Nat.mul_assoc, Nat.mul_div_cancel' hb]
  omega

#print axioms Correction.count
#print axioms represent

def grouped (D : Nat) (n : Nat → Nat) (ms : List Nat) : Nat :=
  (ms.map fun m => n m * (D / m)).sum

private theorem correction_le {D u k : Nat} {ms : List Nat}
    (h : Correction D ms u k) (n : Nat → Nat) (hn : ∀ m ∈ ms, m ≤ n m) :
    u ≤ grouped D n ms := by
  induction h with
  | nil => exact Nat.le_refl 0
  | @step m e z k ms he _ ih =>
    have h₁ := hn m (by simp)
    have h₂ := ih (fun a ha => hn a (by simp [ha]))
    exact Nat.add_le_add (Nat.mul_le_mul_right (D / m) (by omega : e ≤ n m)) h₂

/-- The odd denominator B of the other terms can be used to prescribe
the congruence for the deleted numerator on the chosen groups. -/
theorem prescribe {m₁ : Nat} (h₁ : 0 < m₁) (ms : List Nat)
    (hm : ∀ m ∈ ms, 0 < m) {D R B : Nat} (hd : D = denominator m₁ ms)
    (hr : 2^R ≤ D) (hb : B % 2 = 1) (target : Nat) :
    ∃ e u k, Correction D ms u k ∧ e ≤ (ms.length+2) * m₁ ∧
      B * (e * (D / m₁) + u) % 2^R = target % 2^R := by
  have hc : Nat.Coprime 2 B := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hb, Nat.gcd_one_left]
  obtain ⟨i,hi,heq⟩ := modSolution (Nat.two_pow_pos R) (hc.pow_left R)
    ((ms.length+1)*D) target
  have hi' : (ms.length+1)*D+i ≤ (ms.length+2)*D := by
    rw [Nat.succ_mul (ms.length+1)]
    omega
  obtain ⟨e,u,k,hc',he,hz⟩ := represent h₁ ms hm hd (by omega) hi'
  exact ⟨e, u, k, hc', he, by rw [← hz, Nat.mul_comm B, heq]⟩

/-- Finite form of the deletion argument. The chosen groups have counts
n m. The remaining terms have denominators from the list others. The
result gives a genuine partition, the realizable deletion coefficients,
a bound on the total number removed, and divisibility of the numerator
of the remaining sum on denominator B * D. -/
theorem balancedDeletion {m₁ M U P B D R : Nat} (ms others : List Nat)
    (n : Nat → Nat) (h₁ : 0 < m₁ ∧ m₁ ≤ M)
    (hm : ∀ m ∈ ms, 0 < m ∧ m ≤ M)
    (hn₁ : (ms.length+2) * m₁ < n m₁) (hn : ∀ m ∈ ms, m ≤ n m)
    (hd : D = denominator m₁ ms) (hr : 2^R ≤ D)
    (hU : U = P * B) (hp : 0 < P ∧ P ≤ M) (hb : B % 2 = 1)
    (ho : ∀ m ∈ others, 0 < m ∧ m ∣ U) :
    ∃ keep drop : List Nat, ∃ A e u k : Nat,
      others.Perm (keep ++ drop) ∧ drop.length < P ∧
      B * (keep.map (fun m => U / m)).sum = A * U ∧
      Correction D ms u k ∧ e < n m₁ ∧
      drop.length + e + k ≤ (2*ms.length+3)*M ∧
      e*(D/m₁)+u < grouped D n (m₁ :: ms) ∧
      2^R ∣ A*D + B*(grouped D n (m₁ :: ms) - (e*(D/m₁)+u)) := by
  obtain ⟨keep,drop,A,hperm,hdrop,_,_,hw⟩ := oddDenominator hU hp.1 hb others ho
  obtain ⟨e,u,k,hc,he,hmod⟩ := prescribe h₁.1 ms (fun m h => (hm m h).1)
    hd hr hb (A*D+B*grouped D n (m₁ :: ms))
  have he' := Nat.lt_of_le_of_lt he hn₁
  have hh : e*(D/m₁)+u < grouped D n (m₁ :: ms) := by
    have hdiv : m₁ ∣ D := hd.symm ▸ base_dvd m₁ ms
    have hpos := Nat.lt_of_lt_of_le (Nat.two_pow_pos R) hr
    have hmul := Nat.mul_lt_mul_of_pos_right he' (Nat.div_pos (Nat.le_of_dvd hpos hdiv) h₁.1)
    have hu := correction_le hc n hn
    change e*(D/m₁)+u < n m₁ * (D/m₁) + grouped D n ms
    omega
  refine ⟨keep, drop, A, e, u, k, hperm, hdrop, hw, hc, he', ?_, hh, ?_⟩
  · have hk := hc.count (fun m h => (hm m h).2)
    have heM := Nat.le_trans he (Nat.mul_le_mul_left _ h₁.2)
    rw [Nat.add_mul] at heM
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · rw [Nat.mul_sub, ← Nat.add_sub_assoc (Nat.mul_le_mul_left B (Nat.le_of_lt hh))]
    exact dvd_sub_of_mod_eq hmod

#print axioms prescribe
#print axioms balancedDeletion

private theorem removeTwos (K : Nat) {s a : Nat} (hs : 0 < s)
    (hlt : s < 2^K) (ha : 2^K ∣ a) :
    ∃ i x y : Nat, i < K ∧ s = 2^i*x ∧ a = 2^i*y ∧ x%2 = 1 ∧ y%2 = 0 := by
  induction K generalizing s a with
  | zero =>
    rw [Nat.pow_zero] at hlt
    omega
  | succ K ih =>
    rw [Nat.pow_succ'] at hlt ha
    obtain ⟨b,rfl⟩ := ha
    by_cases h : s % 2 = 1
    · exact ⟨0, s, _, Nat.succ_pos _, by simp, (Nat.one_mul _).symm,
        h, by rw [Nat.mul_assoc, Nat.mul_mod_right]⟩
    obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : s % 2 = 0)
    obtain ⟨i,x,y,hi,hx,hy,hxo,hye⟩ := ih (s := t) (by omega) (by omega)
      (show 2^K ∣ 2^K*b from Nat.dvd_mul_right _ _)
    exact ⟨i+1, x, y, Nat.succ_lt_succ hi, by rw [hx, Nat.pow_succ', Nat.mul_assoc],
      by rw [Nat.mul_assoc 2 (2^K), hy, Nat.pow_succ', Nat.mul_assoc], hxo, hye⟩

/-- With D = 2^j d and s = 2^i x for odd d and x, the scaling factor is
B D / 2^(j+i). It sends s to the odd integer B d x and A / (B D) to
the even integer y. Thus subsets whose sizes have the same exponent i
can use the same factor. -/
theorem parity_power {B D A d R j s : Nat} (hb : B%2 = 1)
    (hd : D = 2^j*d) (ho : d%2 = 1) (hj : j ≤ R) (ha : 2^R ∣ A)
    (hs : 0 < s) (hlt : s < 2^(R-j)) :
    ∃ i x y : Nat, i < R-j ∧ s = 2^i*x ∧ x%2 = 1 ∧
      (B*D)*s = 2^(j+i)*(B*d*x) ∧ A = 2^(j+i)*y ∧ (B*d*x)%2 = 1 ∧ y%2 = 0 := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨i,x,y,hi,hx,hy,hxo,hye⟩ := removeTwos (R-j) hs hlt
    (show 2^(R-j) ∣ 2^(R-j)*t from Nat.dvd_mul_right _ _)
  refine ⟨i, x, y, hi, hx, hxo, ?_, ?_, ?_, hye⟩
  · rw [hd, hx, Nat.pow_add]
    ac_rfl
  · rw [ht, Nat.pow_add, Nat.mul_assoc (2^j), ← hy, ← Nat.mul_assoc, ← Nat.pow_add,
      Nat.add_sub_of_le hj]
  · rw [Nat.mul_mod, Nat.mul_mod B, hb, ho, hxo]

/-- For F = A / (B * D), the two equalities state that scaling the
coefficients s and F by B * D / r gives an odd and an even integer,
respectively. Here D = 2^j * d with d odd and the bound on s is strict. -/
theorem parity {B D A d R j s : Nat} (hb : B%2 = 1)
    (hd : D = 2^j*d) (ho : d%2 = 1) (hj : j ≤ R) (ha : 2^R ∣ A)
    (hs : 0 < s) (hlt : s < 2^(R-j)) :
    ∃ r x y : Nat, 0 < r ∧ (B*D)*s = r*x ∧ A = r*y ∧ x%2 = 1 ∧ y%2 = 0 := by
  obtain ⟨i,x,y,_,_,_,hx,hy,hxo,hye⟩ := parity_power hb hd ho hj ha hs hlt
  exact ⟨2^(j+i), B*d*x, y, Nat.two_pow_pos _, hx, hy, hxo, hye⟩

#print axioms parity_power
#print axioms parity

end Balance
