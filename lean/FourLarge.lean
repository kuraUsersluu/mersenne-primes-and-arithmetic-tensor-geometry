import FourFixed
import FourDouble

/-!
# The large seventh moment

At size t+346232 with t below three times 37748736, unequal constant
terms in the high branch could differ by the first or second multiple.
The coefficient estimates exclude the second. The first determines all
the entries on the side with the larger constant term.
-/

open Polynomial PowerMoments FourRoots FourFixed
namespace FourLarge

private theorem second {f : ℤ[X]} (h0 : f.eval 0 = 75497472)
    (h1 : f.eval 1 = 0) (h16 : f.eval 16 = 0) (h32 : f.eval 32 = 0)
    (h64 : f.eval 64 = 0) (h128 : f.eval 128 = 0)
    (ha : ∀ j, 0 < j → -75843704 ≤ atIndex f j ∧ atIndex f j ≤ 346232)
    (hb : ∀ j k, 0 < j → 0 < k → j ≠ k →
        -75843704 ≤ atIndex f j + atIndex f k ∧ atIndex f j + atIndex f k ≤ 346232) :
    False := by
  obtain ⟨r,rfl⟩ := divide h16 h32 h64 h128
  have hr0 : atIndex r 0 = 18 := by
    rw [at_zero]
    simp only [product, eval_mul, eval_sub, eval_X, eval_C] at h0
    omega
  have hn : r.eval 1 = 0 := by
    simp only [product, eval_mul, eval_sub, eval_X, eval_C] at h1
    omega
  have hz : r ≠ 0 := fun hz => by simp [hz,atIndex] at hr0
  have h₀ : r.coeff 0 = 18 := by simpa [atIndex] using hr0
  have hl : 1 ≤ r.natDegree := by
    by_contra h
    rw [eval_eq_sum_range, show r.natDegree = 0 by omega] at hn
    simp [h₀] at hn
  have high (j : ℤ) (hj : (r.natDegree:ℤ) < j) : atIndex r j = 0 := by
    simp only [atIndex, if_neg (show ¬j < 0 by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have last (h : (r.natDegree:ℤ) = 1) : atIndex r 1 = -18 := by
    rw [eval_eq_sum_range, show r.natDegree = 1 by omega] at hn
    simp [Finset.sum_range_succ,h₀] at hn
    have hh : atIndex r 1 = r.coeff 1 := by simp [atIndex]
    omega
  have next (h : (r.natDegree:ℤ) = 2) : atIndex r 1 + atIndex r 2 = -18 := by
    rw [eval_eq_sum_range, show r.natDegree = 2 by omega] at hn
    simp [Finset.sum_range_succ,h₀] at hn
    have hh : atIndex r 1 = r.coeff 1 := by simp [atIndex]
    have hh' : atIndex r 2 = r.coeff 2 := by simp [atIndex]
    omega
  have hne : atIndex r r.natDegree ≠ 0 := by
    simpa [atIndex,coeff_natDegree] using (leadingCoeff_ne_zero.mpr hz)
  exact FourDouble.impossible (atIndex r) (atIndex (product r)) r.natDegree
    (by omega) hne hr0 (fun j hj => by simp [atIndex,hj]) high last next
    (coefficients r) ha hb

/-- Exhausting the mass in degrees zero, three and five determines
the seventh moment, including for repeated records of one exponent. -/
theorem supported (xs : Data) (h : atIndex (record xs) 3 + atIndex (record xs) 5 +
    (ones xs:ℤ) = moment xs 0) :
    (moment xs 7:ℤ) = ones xs + 2097152 * atIndex (record xs) 3 +
      34359738368 * atIndex (record xs) 5 := by
  induction xs with
  | nil => simp [record,atIndex,ones,moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [step _ _ _ _ (by decide),step _ _ _ _ (by decide),ones,moment,pow_zero,mul_one] at h
    have hh := two_terms xs 3 5 (by decide) (by decide) (by decide)
    specialize ih (by split_ifs at h <;> omega)
    rw [step _ _ _ _ (by decide),step _ _ _ _ (by decide),ones,moment]
    have hor : b = 0 ∨ r = 0 ∨ r = 3 ∨ r = 5 := by split_ifs at h <;> omega
    rcases hor with h | h | h | h
    · simp [h,ih]
    · subst r
      simp only [pow_zero,one_pow,mul_one]
      split_ifs <;> omega
    · subst r
      rw [show ((2:ℕ)^3)^7 = 2097152 by decide, if_neg (by decide : (3:ℕ) ≠ 0)]
      split_ifs <;> omega
    · subst r
      rw [show ((2:ℕ)^5)^7 = 34359738368 by decide, if_neg (by decide : (5:ℕ) ≠ 0)]
      split_ifs <;> omega

theorem rigid {xs ys : Data} (h : Agree xs ys)
    (hx : moment xs 0 ≤ ones xs + 346232)
    (ht : ones xs < 113246208) (hne : ones xs ≠ ones ys) :
    ones xs = ones ys + 37748736 ∧ moment xs 0 = ones xs + 346232 ∧
    atIndex (record xs) 3 = 346000 ∧ atIndex (record xs) 5 = 232 ∧
    moment xs 7 < 2^43 := by
  let f := record xs - record ys
  have e0 : f.eval 0 = (ones xs:ℤ) - ones ys := by rw [eval_sub,sample_zero,sample_zero]
  have hd : (36:ℤ) ∣ f.eval 0 := by have := h.residue; omega
  have e1 : f.eval 1 = 0 := by
    have hh : f.eval (2^0) = 0 := by rw [eval_sub,sample,sample,h.size,sub_self]
    simpa using hh
  have e4 : f.eval 16 = 0 := by
    change f.eval (2^4) = 0
    rw [eval_sub,sample,sample,h.four,sub_self]
  have e5 : f.eval 32 = 0 := by
    change f.eval (2^5) = 0
    rw [eval_sub,sample,sample,h.five,sub_self]
  have e6 : f.eval 64 = 0 := by
    change f.eval (2^6) = 0
    rw [eval_sub,sample,sample,h.six,sub_self]
  have e7 : f.eval 128 = 0 := by
    change f.eval (2^7) = 0
    rw [eval_sub,sample,sample,h.seven,sub_self]
  have he : (37748736:ℤ) ∣ f.eval 0 := by
    obtain ⟨r,hr⟩ := divide e4 e5 e6 e7
    have h0 : f.eval 0 = 4194304 * atIndex r 0 := by
      rw [hr,at_zero]
      simp only [product,eval_mul,eval_sub,eval_X,eval_C]
      ring
    omega
  have hy := mass ys 1 (by decide)
  have hn := h.size
  have cases : f.eval 0 = 37748736 ∨ f.eval 0 = 75497472 := by omega
  have single (j : ℤ) (hj : 0 < j) :
      -(f.eval 0 + 346232) ≤ atIndex f j ∧ atIndex f j ≤ 346232 := by
    have ha := mass xs j hj
    have hb := mass ys j hj
    rw [at_sub]
    omega
  have pair (j k : ℤ) (hj : 0 < j) (hk : 0 < k) (hne : j ≠ k) :
      -(f.eval 0 + 346232) ≤ atIndex f j + atIndex f k ∧
        atIndex f j + atIndex f k ≤ 346232 := by
    have haj := (mass xs j hj).1
    have hak := (mass xs k hk).1
    have hbj := (mass ys j hj).1
    have hbk := (mass ys k hk).1
    have hu := two_terms xs j k hj hk hne
    have hv := two_terms ys j k hj hk hne
    rw [at_sub,at_sub]
    omega
  rcases cases with hc1 | hc2
  · obtain ⟨h3,h5⟩ := critical (by omega : 0 < f.eval 0) hd e1 e4 e5 e6 e7 (by omega)
      (fun j hj => by have := single j hj; omega)
      (fun j k hj hk hne => by have := pair j k hj hk hne; omega)
    rw [at_sub] at h3 h5
    have ha := mass ys 3 (by decide)
    have hb := mass ys 5 (by decide)
    have hs := two_terms xs 3 5 (by decide) (by decide) (by decide)
    have := supported xs (by omega)
    omega
  · exfalso
    exact second hc2 e1 e4 e5 e6 e7
      (fun j hj => by have := single j hj; omega)
      (fun j k hj hk hne => by have := pair j k hj hk hne; omega)

theorem high {xs ys : Data} (h : Agree xs ys)
    (hx : moment xs 0 = ones xs + 346232)
    (ht : ones xs < 113246208) (hc : 2^43 ≤ moment xs 7) :
    ones xs = ones ys := by
  by_contra hne
  exact (not_lt_of_ge hc) (rigid h hx.le ht hne).2.2.2.2

#print axioms rigid
#print axioms supported
#print axioms high
end FourLarge
