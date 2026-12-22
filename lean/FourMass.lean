import FourFixed

/-!
# The sum of the absolute values of polynomial coefficients

For a difference of multiplicity polynomials, common copies of one
cancel. For a polynomial vanishing at one, any sum over a subset of
the degrees has absolute value at most half the norm.
-/

open Polynomial Finset FourFixed FourRoots PowerMoments
namespace FourMass

noncomputable def norm (p : ℤ[X]) : ℤ :=
  ∑ i ∈ range (p.natDegree + 1), |p.coeff i|

theorem norm_nonneg (p : ℤ[X]) : 0 ≤ norm p :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem norm_range {p : ℤ[X]} {n : ℕ} (hn : p.natDegree < n) :
    norm p = ∑ i ∈ range n, |p.coeff i| := by
  apply sum_subset (range_mono hn)
  intro i _ hi
  rw [mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]

theorem eval_one {p : ℤ[X]} {n : ℕ} (hn : p.natDegree < n) :
    p.eval 1 = ∑ i ∈ range n, p.coeff i := by
  simp only [eval_eq_sum_range' hn, one_pow, mul_one]

theorem norm_add (p q : ℤ[X]) : norm (p+q) ≤ norm p + norm q := by
  let n := max p.natDegree q.natDegree + 1
  have h : (p+q).natDegree < n := Nat.lt_succ_of_le (natDegree_add_le _ _)
  rw [norm_range h, norm_range (p:=p) (n:=n) (by unfold n; omega),
    norm_range (p:=q) (n:=n) (by unfold n; omega), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

theorem norm_sub (p q : ℤ[X]) : norm (p-q) ≤ norm p + norm q := by
  let n := max p.natDegree q.natDegree + 1
  have h : (p-q).natDegree < n := Nat.lt_succ_of_le (natDegree_sub_le _ _)
  rw [norm_range h, norm_range (p:=p) (n:=n) (by unfold n; omega),
    norm_range (p:=q) (n:=n) (by unfold n; omega), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_sub]; exact abs_sub _ _

theorem at_nat (p : ℤ[X]) (i : ℕ) : atIndex p i = p.coeff i := by
  simp [atIndex]

theorem abs_at_le (p : ℤ[X]) (j : ℤ) : |atIndex p j| ≤ norm p := by
  by_cases h : j < 0
  · simpa [atIndex,h] using norm_nonneg p
  let n := max p.natDegree j.toNat + 1
  rw [atIndex,if_neg h,norm_range (n:=n) (by unfold n; omega)]
  apply single_le_sum (f:=fun i => |p.coeff i|) (fun _ _ => abs_nonneg _)
  rw [mem_range]
  unfold n
  omega

theorem norm_zero_iff (p : ℤ[X]) : norm p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply Polynomial.ext
    intro i
    have hi := abs_at_le p i
    rw [at_nat,h] at hi
    rw [coeff_zero]
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  · rintro rfl
    simp [norm]

private noncomputable def indices (p : ℤ[X]) :=
  (range (p.natDegree+1)).image (fun i : ℕ => (i:ℤ))

private theorem over_indices (p : ℤ[X]) (s : Finset ℤ)
    (hs : indices p ⊆ s) (f : ℤ → ℤ) (hf : f 0 = 0) :
    (∑ j ∈ s, f (atIndex p j)) = ∑ i ∈ range (p.natDegree+1), f (p.coeff i) := by
  have h : (∑ j ∈ indices p, f (atIndex p j)) = ∑ j ∈ s, f (atIndex p j) := by
    apply sum_subset hs
    intro j _ hj
    by_cases hneg : j < 0
    · rw [atIndex, if_pos hneg,hf]
    have high : p.natDegree < j.toNat := by
      by_contra! hh
      exact hj (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩)
    rw [atIndex, if_neg hneg,coeff_eq_zero_of_natDegree_lt high,hf]
  rw [← h, indices, sum_image (by intro i _ k _ hk; exact Int.ofNat_inj.mp hk)]
  simp only [at_nat]

theorem twice_abs_sum {p : ℤ[X]} (h : p.eval 1 = 0) (s : Finset ℤ) :
    2 * |∑ j ∈ s, atIndex p j| ≤ norm p := by
  let u := indices p ∪ s
  have hu : indices p ⊆ u := subset_union_left
  have hs : s ⊆ u := subset_union_right
  have total : (∑ j ∈ u, atIndex p j) = 0 := by
    have hh := over_indices p u hu id rfl
    simpa only [id_eq, ← eval_one (Nat.lt_succ_self p.natDegree)] using hh.trans
      ((eval_one (Nat.lt_succ_self p.natDegree)).symm.trans h)
  have ha : (∑ j ∈ u, |atIndex p j|) = norm p :=
    over_indices p u hu (fun t => |t|) abs_zero
  have he := sum_sdiff (f:=atIndex p) hs
  rw [total] at he
  have hc := abs_sum_le_sum_abs (atIndex p) (u \ s)
  rw [show (∑ j ∈ u \ s, atIndex p j) = -(∑ j ∈ s, atIndex p j) by omega, abs_neg] at hc
  have hb := abs_sum_le_sum_abs (atIndex p) s
  rw [← ha,← sum_sdiff hs]
  omega

theorem twice_abs_at {p : ℤ[X]} (h : p.eval 1 = 0) (j : ℤ) :
    2 * |atIndex p j| ≤ norm p := by
  simpa using twice_abs_sum h {j}

theorem twice_abs_list {p : ℤ[X]} (h : p.eval 1 = 0) (js : List ℤ) (hn : js.Nodup) :
    2 * |(js.map (atIndex p)).sum| ≤ norm p := by
  rw [← List.sum_toFinset (atIndex p) hn]
  exact twice_abs_sum h _

/-- The equal-size condition permits cancellation at degree zero. -/
theorem record_bound {xs ys : Data} (hs : moment xs 0 = moment ys 0) :
    norm (record xs - record ys) ≤
      2*((moment xs 0:ℤ) - (min (ones xs) (ones ys):ℕ)) := by
  let n := max (record xs).natDegree (record ys).natDegree
  have ex : (record xs).eval 1 = (moment xs 0:ℤ) := by simpa using sample xs 0
  have ey : (record ys).eval 1 = (moment xs 0:ℤ) := by simpa [hs] using sample ys 0
  rw [eval_one (p:=record xs) (n:=n+1) (by unfold n; omega), sum_range_succ',
    coeff_zero_eq_eval_zero, sample_zero] at ex
  rw [eval_one (p:=record ys) (n:=n+1) (by unfold n; omega), sum_range_succ',
    coeff_zero_eq_eval_zero, sample_zero] at ey
  have he : (record xs - record ys).natDegree < n+1 :=
    Nat.lt_succ_of_le (natDegree_sub_le _ _)
  rw [norm_range he, sum_range_succ',coeff_sub,coeff_zero_eq_eval_zero,
    coeff_zero_eq_eval_zero,sample_zero,sample_zero]
  have h : (∑ i ∈ range n, |(record xs - record ys).coeff (i+1)|) ≤
      (∑ i ∈ range n, (record xs).coeff (i+1)) +
      (∑ i ∈ range n, (record ys).coeff (i+1)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hx := (mass xs (↑(i+1:ℕ)) (by omega)).1
    have hy := (mass ys (↑(i+1:ℕ)) (by omega)).1
    rw [at_nat] at hx hy
    rw [coeff_sub, abs_le]
    omega
  rw [Int.abs_eq_natAbs]
  omega

theorem norm_C_mul (p : ℤ[X]) (a : ℤ) : norm (C a*p) = |a| * norm p := by
  rw [norm_range (Nat.lt_succ_of_le (natDegree_C_mul_le a p)),norm,mul_sum]
  simp only [coeff_C_mul, abs_mul]

theorem norm_X_mul (p : ℤ[X]) : norm (X*p) = norm p := by
  by_cases h : p = 0
  · simp [h]
  unfold norm
  rw [natDegree_X_mul h,sum_range_succ']
  simp only [coeff_X_mul,coeff_X_mul_zero,abs_zero,add_zero]

theorem factor_bound (p : ℤ[X]) {a : ℤ} (ha : 0 ≤ a) :
    (a-1)*norm p ≤ norm ((C a-X)*p) := by
  have ht := norm_add ((C a-X)*p) (X*p)
  rw [← add_mul, sub_add_cancel, norm_C_mul, abs_of_nonneg ha, norm_X_mul] at ht
  rw [sub_mul,one_mul]
  omega

theorem factor_bound' (p : ℤ[X]) {a : ℤ} (ha : 0 ≤ a) :
    (a-1)*norm p ≤ norm ((X-C a)*p) := by
  have ht := norm_sub (X*p) ((X-C a)*p)
  rw [← sub_mul, sub_sub_cancel, norm_C_mul, abs_of_nonneg ha, norm_X_mul] at ht
  rw [sub_mul,one_mul]
  omega

noncomputable def triple (r : ℤ[X]) :=
  (C 32-X)*((C 64-X)*((C 128-X)*r))

noncomputable def alt (r : ℤ[X]) :=
  (C 16-X)*((C 32-X)*((C 128-X)*r))

theorem product_strong (r : ℤ[X]) : 3720465 * norm r ≤ norm (product r) := by
  have h1 := factor_bound' r (by decide : (0:ℤ) ≤ 128)
  have h2 := factor_bound' ((X-C 128)*r) (by decide : (0:ℤ) ≤ 64)
  have h3 := factor_bound' ((X-C 64)*((X-C 128)*r)) (by decide : (0:ℤ) ≤ 32)
  have h4 := factor_bound' ((X-C 32)*((X-C 64)*((X-C 128)*r))) (by decide : (0:ℤ) ≤ 16)
  unfold product
  omega

theorem triple_strong (r : ℤ[X]) : 248031 * norm r ≤ norm (triple r) := by
  have h1 := factor_bound r (by decide : (0:ℤ) ≤ 128)
  have h2 := factor_bound ((C 128-X)*r) (by decide : (0:ℤ) ≤ 64)
  have h3 := factor_bound ((C 64-X)*((C 128-X)*r)) (by decide : (0:ℤ) ≤ 32)
  unfold triple
  omega

theorem alt_strong (r : ℤ[X]) : 59055 * norm r ≤ norm (alt r) := by
  have h1 := factor_bound r (by decide : (0:ℤ) ≤ 128)
  have h2 := factor_bound ((C 128-X)*r) (by decide : (0:ℤ) ≤ 32)
  have h3 := factor_bound ((C 32-X)*((C 128-X)*r)) (by decide : (0:ℤ) ≤ 16)
  unfold alt
  omega

theorem product_bound (r : ℤ[X]) : 3684623 * norm r ≤ norm (product r) := by
  have := product_strong r
  have := norm_nonneg r
  omega

theorem triple_bound (r : ℤ[X]) : 247583 * norm r ≤ norm (triple r) := by
  have := triple_strong r
  have := norm_nonneg r
  omega

theorem alt_bound (r : ℤ[X]) : 58703 * norm r ≤ norm (alt r) := by
  have := alt_strong r
  have := norm_nonneg r
  omega


theorem at_neg (p : ℤ[X]) (j : ℤ) : atIndex (-p) j = -atIndex p j := by
  by_cases h : j < 0 <;> simp [atIndex,h]

theorem at_mul_left (p : ℤ[X]) (a j : ℤ) :
    atIndex ((C a-X)*p) j = a * atIndex p j - atIndex p (j-1) := by
  rw [← neg_sub X (C a),neg_mul,at_neg,at_mul,neg_sub]

theorem triple_coeff (r : ℤ[X]) (j : ℤ) :
    atIndex (triple r) j = 262144 * atIndex r j - 14336 * atIndex r (j-1) +
      224 * atIndex r (j-2) - atIndex r (j-3) := by
  simp only [triple, at_mul_left, show j-1-1 = j-2 by omega, show j-2-1 = j-3 by omega]
  ring

theorem alt_coeff (r : ℤ[X]) (j : ℤ) :
    atIndex (alt r) j = 65536 * atIndex r j - 6656 * atIndex r (j-1) +
      176 * atIndex r (j-2) - atIndex r (j-3) := by
  simp only [alt, at_mul_left, show j-1-1 = j-2 by omega, show j-2-1 = j-3 by omega]
  ring


private theorem positive_coeff {p : ℤ[X]} (hp : p ≠ 0) (h1 : p.eval 1 = 0) :
    ∃ i : ℕ, 0 < p.coeff i := by
  by_contra! h
  apply hp
  apply (norm_zero_iff _).mp
  calc
    norm p = ∑ i ∈ range (p.natDegree+1), -p.coeff i :=
      sum_congr rfl fun i _ => abs_of_nonpos (h i)
    _ = -p.eval 1 := by rw [sum_neg_distrib, eval_one (Nat.lt_succ_self p.natDegree)]
    _ = 0 := by rw [h1, neg_zero]

/-- With zero total and constant coefficients, norm below four allows
only a single positive and a single negative unit unless the polynomial vanishes. -/
theorem norm_two {p : ℤ[X]} (h1 : p.eval 1 = 0) (h0 : p.eval 0 = 0)
    (hn : norm p < 4) :
    p = 0 ∨ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ p = X^i - X^j := by
  by_cases hp : p = 0
  · exact Or.inl hp
  obtain ⟨i,hi⟩ := positive_coeff hp h1
  obtain ⟨j,hj⟩ := positive_coeff (neg_ne_zero.mpr hp) (by rw [eval_neg,h1,neg_zero])
  rw [coeff_neg] at hj
  have hzero : p.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,h0]
  have hi0 : 0 < i := by by_contra! ht; rw [show i = 0 by omega,hzero] at hi; omega
  have hj0 : 0 < j := by by_contra! ht; rw [show j = 0 by omega,hzero] at hj; omega
  have hij : i ≠ j := by rintro rfl; omega
  have hpair (a b : ℕ) (hne : a ≠ b) : |p.coeff a + p.coeff b| ≤ 1 := by
    have h := twice_abs_list h1 [↑a, ↑b] (by simp [hne])
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,at_nat,add_zero] at h
    omega
  have hi' := twice_abs_at h1 i
  have hj' := twice_abs_at h1 j
  rw [at_nat,abs_of_pos hi] at hi'
  rw [at_nat,abs_of_neg (by omega)] at hj'
  refine Or.inr ⟨i,j,hi0,hj0,hij,?_⟩
  apply Polynomial.ext
  intro k
  rw [coeff_sub,coeff_X_pow,coeff_X_pow]
  by_cases hki : k = i
  · subst k
    rw [if_pos rfl,if_neg hij]
    omega
  by_cases hkj : k = j
  · subst k
    rw [if_neg hki,if_pos rfl]
    omega
  rw [if_neg hki, if_neg hkj]
  have hki' := abs_le.mp (hpair k i hki)
  have hkj' := abs_le.mp (hpair k j hkj)
  omega

theorem at_X_pow (i : ℕ) (k : ℤ) :
    atIndex (X^i) k = if k = (i:ℤ) then 1 else 0 := by
  by_cases h : k < 0
  · rw [atIndex,if_pos h,if_neg (by omega)]
  rw [atIndex,if_neg h, coeff_X_pow]
  by_cases hk : k = (i:ℤ)
  · rw [if_pos (by omega),if_pos hk]
  rw [if_neg (by omega),if_neg hk]

theorem norm_two_coeff {p : ℤ[X]} (h1 : p.eval 1 = 0) (h0 : p.eval 0 = 0)
    (hn : norm p < 4) :
    p = 0 ∨ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧ i ≠ j ∧
      ∀ k, atIndex p k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  rcases norm_two h1 h0 hn with h | ⟨i,j,hi,hj,hij,h⟩
  · exact Or.inl h
  refine Or.inr ⟨i, j, by omega, by omega, by omega, fun k => ?_⟩
  rw [h, at_sub, at_X_pow, at_X_pow]

#print axioms norm_zero_iff
#print axioms twice_abs_list
#print axioms record_bound
#print axioms product_strong
#print axioms triple_strong
#print axioms alt_strong
#print axioms triple_coeff
#print axioms alt_coeff
#print axioms norm_two
#print axioms norm_two_coeff

end FourMass
