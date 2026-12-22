import FourExceptionalBounds
import FourLists

/-!
# Candidates at orders four, five and seven

A candidate that agrees at these orders with the reference polynomial
has a difference divisible by L = (16−X)(32−X)(128−X). If the constant
terms are equal, the quotient is either zero or X^9−X^10.
-/

open Polynomial Finset FourFixed FourRoots PowerMoments FourMass
namespace FourExceptional

theorem divide {P Q : Data} (hs : ∀ i ∈ [4,5,7], moment P i = moment Q i) :
    ∃ A, record P - record Q = alt A := by
  let f := record P - record Q
  have e4 : f.eval 16 = 0 := by
    change f.eval (2^4) = 0
    rw [eval_sub,sample,sample,hs 4 (by simp),sub_self]
  have e5 : f.eval 32 = 0 := by
    change f.eval (2^5) = 0
    rw [eval_sub,sample,sample,hs 5 (by simp),sub_self]
  have e7 : f.eval 128 = 0 := by
    change f.eval (2^7) = 0
    rw [eval_sub,sample,sample,hs 7 (by simp),sub_self]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr e4)
  rw [hg] at e5 e7
  obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) e5))
  have e7' := next_root (by decide) e7
  rw [hk] at e7'
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) e7'))
  refine ⟨-r,?_⟩
  change f = alt (-r)
  rw [hg,hk,hr,alt]
  ring

theorem at_one {P Q : Data} {A : ℤ[X]} (he : record P - record Q = alt A)
    (hs : moment P 0 = moment Q 0) : A.eval 1 = 0 := by
  have e : (alt A).eval (2^0) = 0 := by
    rw [← he,eval_sub,sample,sample,hs,sub_self]
  simp only [pow_zero,alt,eval_mul,eval_sub,eval_X,eval_C] at e
  omega

theorem at_origin {P Q : Data} {A : ℤ[X]} (he : record P - record Q = alt A) :
    (ones P : ℤ) - ones Q = 65536 * atIndex A 0 := by
  rw [at_zero,← sample_zero,← sample_zero,← eval_sub,he]
  simp only [alt,eval_mul,eval_sub,eval_X,eval_C]
  ring

/-- Comparing the leading coefficients beyond degree thirteen gives
the same degree bound for both quotients, with opposite signs. -/
theorem degree (A : ℤ[X]) (h : ∀ j, 10 < j → atIndex A j ≠ 0 →
    atIndex (alt A) (j+3) = -atIndex A j → False) :
    ∀ j, 10 < j → atIndex A j = 0 := by
  have hb : (A.natDegree:ℤ) ≤ 10 := by
    by_contra! hd
    have hn : A ≠ 0 := by
      rintro rfl
      simp at hd
    have he : atIndex A A.natDegree ≠ 0 := by
      rw [at_nat,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hn
    apply h _ hd he
    rw [alt_coeff,FourLists.high A _ (by omega),FourLists.high A _ (by omega),
      FourLists.high A _ (by omega), show (A.natDegree : ℤ)+3-3 = A.natDegree by omega]
    omega
  exact fun j hj => FourLists.high A j (by omega)

private theorem reference (t : ℕ) (j : ℤ) (hj : 0 < j) :
    atIndex (record [(0,t),(10,348393),(12,232)]) j = base j := by
  rw [step _ _ _ _ hj,step _ _ _ _ hj,step _ _ _ _ hj, if_neg (show j ≠ (↑(0:ℕ):ℤ) by omega)]
  simp [record,atIndex,base]

private theorem outside {B : ℤ[X]} (h0 : B.eval 0 = 0) (h1 : B.eval 1 = 0)
    (hn : norm B < 12) (hp : ∀ j, 0 < j → 0 ≤ base j + atIndex (alt B) j) :
    ∀ j, j ≠ 10 → 0 ≤ atIndex B j := by
  have hb (j : ℤ) : -5 ≤ atIndex B j ∧ atIndex B j ≤ 5 := by
    have hh := twice_abs_at h1 j
    rw [Int.abs_eq_natAbs] at hh
    omega
  intro j hj
  rcases lt_trichotomy j 0 with hj' | rfl | hj'
  · simp [atIndex,hj']
  · rw [at_zero,h0]
  have ht : base j ≤ 232 := by
    rw [base, if_neg hj]
    split <;> omega
  specialize hp j hj'
  rw [alt_coeff] at hp
  have := hb (j-1)
  have := hb (j-2)
  have := hb (j-3)
  omega

private theorem small {B : ℤ[X]} (h1 : B.eval 1 = 0)
    (hp : ∀ j, 0 < j → 0 ≤ base j + atIndex (alt B) j)
    (ho : ∀ j, j ≠ 10 → 0 ≤ atIndex B j) : norm B < 4 := by
  have hz : ∀ j, 10 < j → atIndex B j = 0 := by
    apply degree B
    intro j hj hne he
    have := ho j (by omega)
    specialize hp (j+3) (by omega)
    rw [he, base,if_neg (by omega),if_neg (by omega)] at hp
    omega
  have h10 : -1 ≤ B.coeff 10 := by
    specialize hp 12 (by decide)
    rw [alt_coeff,hz 12 (by decide), hz (12-1) (by decide)] at hp
    change 0 ≤ 232 + (65536 * 0 - 6656 * 0 + 176 * atIndex B 10 - atIndex B 9) at hp
    have h9 := ho 9 (by decide)
    have h : atIndex B 10 = B.coeff 10 := at_nat B 10
    omega
  let n := max B.natDegree 10 + 1
  have ht : B.natDegree < n := by unfold n; omega
  have hsum : norm B ≤ ∑ i ∈ range n, (B.coeff i + if i = 10 then 2 else 0) := by
    rw [norm_range ht]
    apply sum_le_sum
    intro i _
    by_cases hi : i = 10
    · subst i
      rw [if_pos rfl,abs_le]
      omega
    have he := ho i (by omega)
    rw [at_nat] at he
    rw [if_neg hi,abs_of_nonneg he,add_zero]
  rw [sum_add_distrib,← eval_one ht, h1, sum_ite_eq',
    if_pos (mem_range.mpr (show 10 < n by unfold n; omega))] at hsum
  omega


private theorem alternatives {B : ℤ[X]} (h0 : B.eval 0 = 0) (h1 : B.eval 1 = 0)
    (hn : norm B < 12) (hp : ∀ j, 0 < j → 0 ≤ base j + atIndex (alt B) j) :
    B = 0 ∨ ∀ k : ℤ, atIndex B k =
        (if k = 9 then 1 else 0) - (if k = 10 then 1 else 0) := by
  have ho := outside h0 h1 hn hp
  rcases norm_two_coeff h1 h0 (small h1 hp ho) with h|⟨i,j,hi,_,hij,he⟩
  · exact Or.inl h
  have hj : j = 10 := by
    by_contra hn
    specialize ho j hn
    rw [he,if_neg (Ne.symm hij),if_pos rfl] at ho
    omega
  subst j
  have hi9 : i = 9 := by
    by_contra h
    specialize hp (i+1) (by omega)
    rw [base,if_neg (by omega),alt_coeff,he,he,he,he] at hp
    rw [if_neg (show i+1 ≠ i by omega),if_neg (show i+1 ≠ 10 by omega),
      if_pos (show i+1-1 = i by omega),if_neg (show i+1-1 ≠ 10 by omega),
      if_neg (show i+1-2 ≠ i by omega),if_neg (show i+1-3 ≠ i by omega)] at hp
    split_ifs at hp <;> omega
  subst i
  exact Or.inr he

private theorem shifted_coeff (B : ℤ[X]) (he : ∀ k : ℤ, atIndex B k =
    (if k = 9 then 1 else 0) - (if k = 10 then 1 else 0)) (j : ℤ) :
    base j + atIndex (alt B) j = (if j = 9 then 65536 else 0) +
      (if j = 10 then 276201 else 0) + (if j = 11 then 6832 else 0) +
      (if j = 12 then 55 else 0) + (if j = 13 then 1 else 0) := by
  rw [base,alt_coeff,he,he,he,he]
  by_cases h9 : j = 9
  · subst j; decide
  by_cases h10 : j = 10
  · subst j; decide
  by_cases h11 : j = 11
  · subst j; decide
  by_cases h12 : j = 12
  · subst j; decide
  by_cases h13 : j = 13
  · subst j; decide
  simp only [if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,
    if_neg (show j-1 ≠ 9 by omega),if_neg (show j-1 ≠ 10 by omega),
    if_neg (show j-2 ≠ 9 by omega),if_neg (show j-2 ≠ 10 by omega),
    if_neg (show j-3 ≠ 9 by omega),if_neg (show j-3 ≠ 10 by omega)]
  decide

theorem candidates (P : Data) (t : ℕ) (hp : moment P 0 = t+348625) (hop : ones P = t)
    (hs : ∀ i ∈ [4,5,7], moment P i = moment [(0,t),(10,348393),(12,232)] i) :
    ∃ m, Profile (atIndex (record P)) m := by
  let F : Data := [(0,t),(10,348393),(12,232)]
  have hf : moment F 0 = t + 348625 := by simp [F,moment]
  have hof : ones F = t := by simp [F,ones]
  obtain ⟨B,he⟩ := divide (Q:=F) hs
  have h0 : B.eval 0 = 0 := by
    have h := at_origin he
    rw [at_zero] at h
    omega
  have h1 := at_one he (hp.trans hf.symm)
  have hn : norm B < 12 := by
    have h := record_bound (hp.trans hf.symm)
    rw [he,hop,hof] at h
    have := alt_bound B
    omega
  have hc (j : ℤ) (hj : 0 < j) :
      atIndex (record P) j = base j + atIndex (alt B) j := by
    rw [← he,at_sub, reference t j hj]
    omega
  have hpos (j : ℤ) (hj : 0 < j) : 0 ≤ base j + atIndex (alt B) j := by
    rw [← hc j hj]
    exact (mass P j hj).1
  rcases alternatives h0 h1 hn hpos with hb | hb
  · refine ⟨10, original _ ?_⟩
    intro j hj
    rw [hc j hj,hb]
    simp [alt,atIndex]
  · refine ⟨9, shifted _ ?_⟩
    intro j hj
    rw [hc j hj, shifted_coeff _ hb]

#print axioms divide
#print axioms at_one
#print axioms at_origin
#print axioms degree
#print axioms candidates

end FourExceptional
