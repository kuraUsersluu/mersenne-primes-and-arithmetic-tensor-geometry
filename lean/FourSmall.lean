import FourFixed

/-!
# Switching from order four to order three

The seventh moment bounds both the degree of a multiplicity polynomial
and its coefficient in degree five. The other observations then rule out
a change in the constant term at a cost of at most 346232 nonunits.
-/

open Polynomial FourFixed FourRoots PowerMoments
namespace FourSmall

theorem low (xs : Data) (h : moment xs 7 < 2^43) :
    (record xs).natDegree ≤ 6 ∧ atIndex (record xs) 5 ≤ 255 := by
  induction xs with
  | nil => simp [record, atIndex]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [moment,pow_right_comm] at h
    change b * 128^r + moment xs 7 < 8796093022208 at h
    obtain ⟨hd,h5⟩ := ih (by omega)
    constructor
    · by_cases hb : b = 0
      · simpa [record,hb] using hd
      have hr : r ≤ 6 := by
        by_contra! he
        have hh := Nat.mul_le_mul (show 1 ≤ b by omega)
          (Nat.pow_le_pow_right (show 0 < 128 by decide) he)
        change 562949953421312 ≤ b * 128^r at hh
        omega
      rw [record]
      have hterm : (C (b:ℤ)*X^r).natDegree ≤ 6 := by
        apply natDegree_mul_le.trans
        rw [natDegree_C,natDegree_X_pow]
        omega
      exact natDegree_add_le_of_le hterm hd
    · rw [step _ _ _ _ (by decide)]
      by_cases hr : r = 5
      · subst r
        -- Keep the combined contribution of repeated entries at exponent five.
        have aux (ys : Data) : 34359738368 * atIndex (record ys) 5 ≤ (moment ys 7:ℤ) := by
          induction ys with
          | nil => simp [record,atIndex,moment]
          | cons y ys hi =>
            rcases y with ⟨u,v⟩
            rw [step _ _ _ _ (by decide),moment]
            by_cases hu : u = 5
            · subst u
              change 34359738368 * ((if (5:ℤ) = 5 then (v:ℤ) else 0) + _) ≤
                ((v * 34359738368 + moment ys 7:ℕ):ℤ)
              split_ifs <;> omega
            · split_ifs <;> omega
        have := aux xs
        change b * 34359738368 + moment xs 7 < 8796093022208 at h
        split_ifs <;> omega
      · split_ifs <;> omega

private noncomputable def product3 (r : ℤ[X]) :=
  (X-C 8)*((X-C 32)*((X-C 64)*((X-C 128)*r)))

private theorem divide3 {f : ℤ[X]} (h8 : f.eval 8 = 0) (h32 : f.eval 32 = 0)
    (h64 : f.eval 64 = 0) (h128 : f.eval 128 = 0) :
    ∃ r, f = product3 r := by
  obtain ⟨f₁,h₁⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr h8)
  rw [h₁] at h32 h64 h128
  obtain ⟨f₂,h₂⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) h32))
  have h64' := next_root (by decide) h64
  have h128' := next_root (by decide) h128
  rw [h₂] at h64' h128'
  obtain ⟨f₃,h₃⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) h64'))
  have h128'' := next_root (by decide) h128'
  rw [h₃] at h128''
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) h128''))
  exact ⟨r,by rw [h₁,h₂,h₃,hr]; rfl⟩

private theorem degree {r : ℤ[X]} (hz : r ≠ 0) :
    (product3 r).natDegree = 4 + r.natDegree := by
  have h (a : ℤ) : X - C a ≠ (0:ℤ[X]) := by
    intro he
    have := natDegree_X_sub_C a
    rw [he,natDegree_zero] at this
    contradiction
  have h1 := mul_ne_zero (h 128) hz
  have h2 := mul_ne_zero (h 64) h1
  have h3 := mul_ne_zero (h 32) h2
  rw [product3, natDegree_mul (h 8) h3, natDegree_mul (h 32) h2,
    natDegree_mul (h 64) h1, natDegree_mul (h 128) hz]
  simp only [natDegree_X_sub_C]
  omega

/-- In the low branch only the coefficients in degrees two and five
of the difference need upper bounds. -/
theorem small {f : ℤ[X]} (hd : f.natDegree ≤ 6)
    (ho : -346232 ≤ f.eval 0) (hm : (36:ℤ) ∣ f.eval 0)
    (h1 : f.eval 1 = 0) (h8 : f.eval 8 = 0) (h32 : f.eval 32 = 0)
    (h64 : f.eval 64 = 0) (h128 : f.eval 128 = 0)
    (h2 : atIndex f 2 ≤ 346232) (h5 : atIndex f 5 ≤ 255) :
    f.eval 0 = 0 := by
  obtain ⟨r,rfl⟩ := divide3 h8 h32 h64 h128
  have he : (product3 r).eval 0 = 2097152 * atIndex r 0 := by
    rw [at_zero]
    simp only [product3,eval_mul,eval_sub,eval_X,eval_C]
    ring
  by_contra hn
  have hz : r ≠ 0 := fun hr => by simp [hr,product3] at hn
  rw [degree hz] at hd
  have hs : r.eval 1 = 0 := by
    simp only [product3,eval_mul,eval_sub,eval_X,eval_C] at h1
    omega
  have hr : atIndex r 0 + atIndex r 1 + atIndex r 2 = 0 := by
    rw [eval_eq_sum_range' (show r.natDegree < 3 by omega)] at hs
    simpa [atIndex,Finset.sum_range_succ] using hs
  have high (i : ℤ) (hi : 2 < i) : atIndex r i = 0 := by
    simp only [atIndex, if_neg (show ¬i < 0 by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have coeff (j : ℤ) :
      atIndex (product3 r) j = 2097152 * atIndex r j - 376832 * atIndex r (j-1)
        + 16128 * atIndex r (j-2) - 232 * atIndex r (j-3) + atIndex r (j-4) := by
    simp only [product3, at_mul, show j-1-1 = j-2 by omega,
      show j-2-1 = j-3 by omega, show j-3-1 = j-4 by omega]
    ring
  rw [coeff, show atIndex r (2-3) = 0 by simp [atIndex],
    show atIndex r (2-4) = 0 by simp [atIndex]] at h2
  rw [coeff, high 5 (by decide), high (5-1) (by decide), high (5-2) (by decide)] at h5
  change 2097152 * atIndex r 2 - 376832 * atIndex r 1 + 16128 * atIndex r 0 -
    232 * 0 + 0 ≤ 346232 at h2
  change 2097152 * 0 - 376832 * 0 + 16128 * 0 - 232 * atIndex r 2 + atIndex r 1 ≤ 255 at h5
  have ha : 9 ≤ atIndex r 0 := by omega
  omega

#print axioms low
#print axioms small
end FourSmall
