import FourTransfer
import FourIndex
import FourWeights

/-!
# Comparing all candidates after orders five, six, seven

P and F have the prescribed number of ones. A fourth answer is shared
by P and Q, which give different decisions. The two quotients by T are
A = (P - Q)/T and B = (P - F)/T. Working with A - B uses the known
large coefficient of F even if it has moved to a new position in P.
-/

open Polynomial FourFixed FourRoots PowerMoments FourMass
namespace FourComparison

structure Candidates (P Q F : Data) (d : ℤ) : Prop where
  size : moment P 0 = moment Q 0
  sizeF : moment P 0 = moment F 0
  same : ones P = ones F
  diff : ones P ≠ ones Q
  residue : ones P % 36 = ones Q % 36
  count : ones P < 113246208
  extra : moment P 0 ≤ ones P + 360753
  degree : 3 ≤ d
  many : 346000 ≤ atIndex (record F) d
  first : ∀ i ∈ [5,6,7], moment P i = moment F i
  other : ∀ i ∈ [5,6,7], moment P i = moment Q i

structure Quotients (P Q F : Data) (d y : ℤ) (A B : ℤ[X]) (m : ℤ) : Prop where
  eqA : record P - record Q = triple A
  eqB : record P - record F = triple B
  coeffB : ∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=d then 1 else 0)
  moved : (moment F 0:ℤ) - ones F - atIndex (record F) d < 14335 →
    (m = d ∨ m+1 = d) ∧ ∀ j : ℤ, 0 < j → j < m → atIndex (record P) j = atIndex (record F) j
  div : 9*y ∣ atIndex A 0
  constant : 0 < atIndex A 0 ∧ atIndex A 0 ≤ 414
  bound : ∀ j, -460 ≤ atIndex A j ∧ atIndex A j ≤ 460
  small : ones P < 75497472 → atIndex A 0 ≤ 270 ∧
    ∀ j, -306 ≤ atIndex A j ∧ atIndex A j ≤ 306
  position : 2 ≤ m
  leading : atIndex A m = 1
  lower : ∀ j, 2 ≤ j → j < m → atIndex A j ≤ 0
  one : ((List.range (m.toNat+1)).map (fun i : ℕ => atIndex A i)).sum = 0
  root : ((List.range (m.toNat+1)).map (fun i : ℕ => atIndex A i * y^i)).sum = 0
  weight : (y-1)*atIndex A 0 ≤ y^m.toNat-y

variable {P Q F : Data} {d y : ℤ} {A B : ℤ[X]}

theorem le_term (he : record P - record Q = triple A) (j : ℤ) (hj : 0 < j) :
    atIndex (triple A) j ≤ atIndex (record P) j := by
  rw [← he,at_sub]
  exact sub_le_self _ (mass Q j hj).1

private theorem at_one (he : record P - record Q = triple A)
    (hs : moment P 0 = moment Q 0) : A.eval 1 = 0 := by
  have h : (triple A).eval (2^0) = 0 := by rw [← he,eval_sub,sample,sample,hs,sub_self]
  simp only [pow_zero,triple,eval_mul,eval_sub,eval_X,eval_C] at h
  omega

private theorem at_origin (he : record P - record Q = triple A) :
    (ones P:ℤ) - ones Q = 262144 * atIndex A 0 := by
  rw [at_zero,← sample_zero,← sample_zero,← eval_sub,he]
  simp only [triple,eval_mul,eval_sub,eval_X,eval_C]
  ring

private theorem size_bound (he : record P - record Q = triple A)
    (hs : moment P 0 = moment Q 0) (hm : moment P 0 ≤ ones P + 360753)
    (h0 : 0 < atIndex A 0) (j : ℤ) :
    -(262144 * atIndex A 0+360753) ≤ 248031 * atIndex A j ∧
    248031 * atIndex A j ≤ 262144 * atIndex A 0+360753 := by
  have := at_origin he
  have hg := record_bound hs
  rw [he] at hg
  have := triple_strong A
  have := twice_abs_at (at_one he hs) j
  have := le_abs_self (atIndex A j)
  have := neg_le_abs (atIndex A j)
  omega

private theorem root (he : record P - record Q = triple A)
    (hy : y = 2 ∨ y = 8) (heval : (record P).eval y = (record Q).eval y) :
    A.eval y = 0 := by
  have h : (triple A).eval y = 0 := by rw [← he,eval_sub,heval,sub_self]
  rcases hy with rfl | rfl <;> simp only [triple,eval_mul,eval_sub,eval_X,eval_C] at h <;> omega

private theorem constant (c : Candidates P Q F d) (he : record P - record Q = triple A)
    (hy : y = 2 ∨ y = 8) (hroot : A.eval y = 0) :
    9*y ∣ atIndex A 0 ∧ 0 < atIndex A 0 ∧ atIndex A 0 ≤ 414 ∧
    (ones P < 75497472 → atIndex A 0 ≤ 270) := by
  have hn := at_origin he
  have hd : y ∣ atIndex A 0 := by
    obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hroot)
    rw [at_zero,hR,eval_mul,eval_sub,eval_X,eval_C]
    exact ⟨-R.eval 0,by ring⟩
  have hm : (9:ℤ) ∣ atIndex A 0 := by
    have h36 : (36:ℤ) ∣ (ones P:ℤ) - ones Q := by have := c.residue; omega
    have hh : (9:ℤ) ∣ 262144 * atIndex A 0 := hn ▸ dvd_trans (by decide) h36
    obtain ⟨u,hu⟩ := hh
    exact ⟨u-29127*atIndex A 0, by omega⟩
  have hdiv : 9*y ∣ atIndex A 0 := by
    clear hn
    rcases hy with rfl | rfl <;> norm_num <;> omega
  have h18 : 18 ∣ atIndex A 0 := by
    exact dvd_trans (by rcases hy with rfl | rfl <;> decide) hdiv
  refine ⟨hdiv,?_⟩
  clear hd hm hdiv
  have := c.count
  have := c.diff
  have := c.size
  have := c.extra
  have := mass Q 1 (by decide)
  omega

private theorem upper (c : Candidates P Q F d) (he : record P - record Q = triple A)
    (hb : record P - record F = triple B) {m : ℤ}
    (hc : ∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=d then 1 else 0))
    (hm : 1 ≤ m) (h0 : 0 < atIndex A 0 ∧ atIndex A 0 ≤ 414) :
    ∀ j : ℤ, 2 ≤ j → atIndex A j ≤ (if j = m then 1 else 0) := by
  have hd := c.degree
  have hf : moment F 0 ≤ ones F + 360753 := by rw [← c.sizeF,← c.same]; exact c.extra
  have hr : record F - record Q = triple (A-B) := by
    rw [show record F - record Q = (record P - record Q) - (record P - record F) by ring,
      he,hb,triple,triple,triple]
    simp only [mul_sub]
  have hzero : atIndex (A-B) 0 = atIndex A 0 := by
    rw [at_sub,hc,if_neg (by omega),if_neg (by omega)]
    omega
  have hj (j : ℤ) : -460 ≤ atIndex (A-B) j ∧ atIndex (A-B) j ≤ 460 := by
    have := size_bound hr (c.sizeF.symm.trans c.size) hf (by omega) j
    omega
  have hfj (j : ℤ) (h : 0 < j) :
      atIndex (record F) j ≤ (if j=d then 360753 else 14753) := by
    split
    · have := mass F j h
      omega
    · next hne =>
      have := two_terms F j d h (by omega) hne
      have := c.many
      omega
  have hfq (j : ℤ) (h : 0 < j) := le_term hr j h
  simp only [triple_coeff] at hfq
  intro j h
  have hx := FourIndex.upper (atIndex (A-B)) (atIndex (record F)) d hd
    (by omega) hj (fun i hi => by simp [atIndex,hi]) hfj hfq j h
  rw [at_sub,hc] at hx
  omega

private theorem finite (A : ℤ[X]) (m y : ℤ) (h1 : A.eval 1 = 0) (h2 : A.eval y = 0) :
    ∃ n : ℕ, m ≤ n ∧ (∀ j : ℤ, n < j → atIndex A j = 0) ∧
      ((List.range (n+1)).map (fun i : ℕ => atIndex A i)).sum = 0 ∧
      ((List.range (n+1)).map (fun i : ℕ => atIndex A i * y^i)).sum = 0 := by
  let n := max m.toNat A.natDegree
  have hz (j : ℤ) (hj : (n:ℤ) < j) := FourLists.high A j (by unfold n at hj; omega)
  refine ⟨n,by unfold n; omega,hz,?_,?_⟩
  · simpa only [Int.toNat_natCast] using (FourLists.one A n (by omega) hz).trans h1
  · simpa only [Int.toNat_natCast] using (FourLists.eval A y n (by omega) hz).trans h2

theorem compare (c : Candidates P Q F d) (hy : y = 2 ∨ y = 8)
    (heval : (record P).eval y = (record Q).eval y) :
    ∃ A B m, Quotients P Q F d y A B m := by
  obtain ⟨A,he⟩ := FourTransfer.factor P Q (c.other 5 (by simp))
    (c.other 6 (by simp)) (c.other 7 (by simp))
  obtain ⟨B,hb⟩ := FourTransfer.factor P F (c.first 5 (by simp))
    (c.first 6 (by simp)) (c.first 7 (by simp))
  have hf : moment F 0 ≤ ones F + 360753 := by rw [← c.sizeF,← c.same]; exact c.extra
  obtain ⟨m,hm,hc,hmv⟩ := FourTransfer.move P F B d c.degree c.sizeF c.same hf c.many hb
  have hr := root he hy heval
  obtain ⟨hdiv,hp,hu,hl⟩ := constant c he hy hr
  have hi := upper c he hb hc hm ⟨hp,hu⟩
  have h1 := at_one he c.size
  obtain ⟨hpos,ham,hz,hw⟩ := FourWeights.top (atIndex A) m y hy hm hp hi (finite A m y h1 hr)
  refine ⟨A,B,m,he,hb,hc,hmv,hdiv,⟨hp,hu⟩,?_,?_,hpos,ham,?_,
    (FourLists.one A m (by omega) hz).trans h1,
    (FourLists.eval A y m (by omega) hz).trans hr,hw⟩
  · intro j
    have := size_bound he c.size c.extra hp j
    omega
  · intro h
    refine ⟨hl h,fun j => ?_⟩
    have := size_bound he c.size c.extra hp j
    have := hl h
    omega
  · intro j hj hu
    simpa only [if_neg (ne_of_lt hu)] using hi j hj

#print axioms compare
end FourComparison
