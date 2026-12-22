import FourLists

/-!
# Identifying the exceptional polynomial from orders five and seven

Consider 4^12 times the fifth moment minus the seventh moment.
The coefficient of degree twelve disappears, and the weights in
higher degrees are negative. For comparison, we measure these
weights in units of 4^12 · 32^9 = 2^69.
-/

open Polynomial FourFixed FourRoots FourMass PowerMoments
namespace FourTen

private def weight (r : ℕ) : ℤ := (2^r)^5 * (4^12 - (2^r)^2)

private theorem small (r : ℕ) (hr : r ≤ 9) : weight r ≤ 2^69 := by
  have h : (2:ℤ)^r ≤ 2^9 := pow_le_pow_right₀ (by decide) hr
  calc
    _ ≤ ((2:ℤ)^r)^5 * 4^12 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sub_le_self _ (by positivity)
    _ ≤ ((2:ℤ)^9)^5 * 4^12 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 5) (by positivity)
    _ = _ := by decide

private theorem upper (r : ℕ) : weight r ≤ 768 * 2^69 := by
  by_cases hr : r ≤ 9
  · exact le_trans (small r hr) (by decide)
  by_cases h10 : r = 10
  · subst r
    decide
  by_cases h11 : r = 11
  · subst r
    decide
  have h : (2:ℤ)^12 ≤ 2^r := pow_le_pow_right₀ (by decide) (by omega)
  have h' : (4:ℤ)^12 ≤ (2^r)^2 :=
    le_trans (show (4:ℤ)^12 ≤ (2^12)^2 by decide) (pow_le_pow_left₀ (by decide) h 2)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h'))
    (by decide)

private def test (F : Data) : ℤ :=
  4^12 * (moment F 5:ℤ) - (moment F 7:ℤ) - (4^12-1) * (ones F:ℤ)

private theorem test_cons (r b : ℕ) (F : Data) :
    test ((r,b)::F) = (if r = 0 then 0 else (b:ℤ) * weight r) + test F := by
  simp only [test, moment, ones, weight]
  split_ifs with h
  · subst r
    push_cast
    ring
  · push_cast
    ring

private theorem estimate (F : Data) (d : ℤ) (hd : 3 ≤ d ∧ d ≤ 9) :
    test F ≤ 2^69 * ((moment F 0:ℤ) - ones F) +
      (768 * 2^69) * ((moment F 0:ℤ) - ones F - atIndex (record F) d) := by
  induction F with
  | nil => simp [test,moment,ones,atIndex,record]
  | cons p F ih =>
    rcases p with ⟨r,b⟩
    rw [test_cons,step _ _ _ d (by omega),moment,ones,pow_zero,mul_one]
    by_cases hr : r = 0
    · subst r
      rw [if_pos rfl, if_pos rfl, if_neg (show d ≠ (↑(0:ℕ):ℤ) by omega)]
      omega
    rw [if_neg hr,if_neg hr]
    by_cases he : d = r
    · rw [if_pos he]
      have h := mul_le_mul_of_nonneg_left (small r (by omega)) (Int.natCast_nonneg b)
      omega
    · rw [if_neg he]
      have h := mul_le_mul_of_nonneg_left (upper r) (Int.natCast_nonneg b)
      omega

private theorem exact_test (t : ℕ) :
    test [(0,t),(10,348393),(12,232)] = 348393 * 30 * 2^69 := by
  rw [test_cons, if_pos rfl, zero_add]
  decide

variable (F : Data) (t : ℕ) (d : ℤ) (hd : 3 ≤ d ∧ d ≤ 10) (ho : ones F = t)
  (hs : moment F 0 = t + 348625) (hf : 346000 ≤ atIndex (record F) d)
  (h12 : 232 ≤ atIndex (record F) (d+2))
  (h10 : d = 10 → 348393 ≤ atIndex (record F) d)

include hd ho hs hf h12 h10

/-- The two lower bounds account for the entire mass in positive degrees. -/
theorem record_eq (he : d = 10) :
    record F = record [(0,t),(10,348393),(12,232)] := by
  subst d
  have ht := h10 rfl
  change 232 ≤ atIndex (record F) 12 at h12
  have hu := two_terms F 10 12 (by decide) (by decide) (by decide)
  have ht' : atIndex (record F) 10 = 348393 := by omega
  have hw' : atIndex (record F) 12 = 232 := by omega
  apply Polynomial.ext
  intro k
  rw [← at_nat,← at_nat]
  by_cases hz : k = 0
  · subst k
    simp only [Int.natCast_zero,at_zero,sample_zero,ho]
    simp [ones]
  have hk : 0 < (k:ℤ) := by omega
  conv =>
    rhs
    rw [step _ _ _ _ hk, step _ _ _ _ hk, step _ _ _ _ hk]
  have hn : atIndex (record []) k = 0 := by simp [atIndex,record]
  rw [if_neg (show (k:ℤ) ≠ (↑(0:ℕ):ℤ) by omega),hn]
  by_cases hkt : k = 10
  · subst k
    norm_num [ht']
  by_cases hkw : k = 12
  · subst k
    norm_num [hw']
  have hn' := FourLists.upper F [10,12,k] (by simp; omega) (by simp; omega)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hn'
  have hlow := (mass F k hk).1
  split_ifs <;> omega

theorem all (he : d = 10) (i : ℕ) :
    moment F i = moment [(0,t),(10,348393),(12,232)] i := by
  apply Int.ofNat_inj.mp
  rw [← sample,← sample,record_eq F t d hd ho hs hf h12 h10 he]

theorem four (he : d = 10) :
    moment F 4 = moment [(0,t),(10,348393),(12,232)] 4 :=
  all F t d hd ho hs hf h12 h10 he 4

theorem match_ten :
    (moment F 5 = moment [(0,t),(10,348393),(12,232)] 5 ∧
     moment F 7 = moment [(0,t),(10,348393),(12,232)] 7) ↔ d = 10 := by
  constructor
  · rintro ⟨h5,h7⟩
    by_contra hh
    have he : test F = test [(0,t),(10,348393),(12,232)] := by
      simp only [test,h5,h7,ho]
      simp [ones]
    have hu := estimate F d (by omega)
    rw [he,exact_test] at hu
    omega
  · intro he
    exact ⟨all F t d hd ho hs hf h12 h10 he 5,
           all F t d hd ho hs hf h12 h10 he 7⟩

#print axioms record_eq
#print axioms all
#print axioms four
#print axioms match_ten

end FourTen
