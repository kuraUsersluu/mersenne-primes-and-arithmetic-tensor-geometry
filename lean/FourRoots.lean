import FourCoefficients
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A lower bound for the positive coefficients of a difference

Divisibility at the origin and four integer roots force enough mass
away from the constant term. Coefficients at negative indices are zero.
-/

open Polynomial
namespace FourRoots

def atIndex (f : ℤ[X]) (j : ℤ) : ℤ :=
  if j < 0 then 0 else f.coeff j.toNat

theorem at_zero (f : ℤ[X]) : atIndex f 0 = f.eval 0 := by
  simp [atIndex, coeff_zero_eq_eval_zero]

theorem at_sub (f g : ℤ[X]) (j : ℤ) :
    atIndex (f-g) j = atIndex f j - atIndex g j := by
  by_cases h : j < 0 <;> simp [atIndex,h]

theorem at_mul (f : ℤ[X]) (a j : ℤ) :
    atIndex ((X-C a)*f) j = atIndex f (j-1) - a * atIndex f j := by
  rw [sub_mul, at_sub]
  rcases lt_trichotomy j 0 with h|h|h
  · simp [atIndex,h,show j-1 < 0 by omega]
  · subst j
    simp [atIndex]
  · have hj : ¬j-1 < 0 := by omega
    simp only [atIndex, if_neg (not_lt.mpr h.le), if_neg hj, coeff_C_mul]
    rw [show j.toNat = (j-1).toNat+1 by omega, coeff_X_mul]

noncomputable def product (r : ℤ[X]) :=
  (X-C 16)*((X-C 32)*((X-C 64)*((X-C 128)*r)))

theorem coefficients (r : ℤ[X]) (j : ℤ) :
    atIndex (product r) j =
    4194304 * atIndex r j - 491520 * atIndex r (j-1) +
       17920 * atIndex r (j-2) - 240 * atIndex r (j-3) + atIndex r (j-4) := by
  simp only [product, at_mul, show j-1-1 = j-2 by omega,
    show j-2-1 = j-3 by omega, show j-3-1 = j-4 by omega]
  ring

theorem next_root {f : ℤ[X]} {a b : ℤ} (hne : b ≠ a)
    (h : ((X-C a)*f).eval b = 0) : f.eval b = 0 := by
  rw [eval_mul,eval_sub,eval_X,eval_C] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem divide {f : ℤ[X]} (h16 : f.eval 16 = 0) (h32 : f.eval 32 = 0)
    (h64 : f.eval 64 = 0) (h128 : f.eval 128 = 0) :
    ∃ r, f = product r := by
  obtain ⟨f₁,h₁⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr h16)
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

private theorem constant {r : ℤ[X]} (h0 : 0 < (product r).eval 0)
    (h36 : (36 : ℤ) ∣ (product r).eval 0) :
    37748736 ≤ (product r).eval 0 ∧
      ((product r).eval 0 ≤ 38094968 → (product r).eval 0 = 37748736 ∧ atIndex r 0 = 9) := by
  have he : (product r).eval 0 = 4194304 * atIndex r 0 := by
    rw [at_zero]
    simp only [product, eval_mul, eval_sub, eval_X, eval_C]
    ring
  omega

theorem multiple {f : ℤ[X]} (h0 : 0 < f.eval 0) (h36 : (36 : ℤ) ∣ f.eval 0)
    (h16 : f.eval 16 = 0) (h32 : f.eval 32 = 0) (h64 : f.eval 64 = 0)
    (h128 : f.eval 128 = 0) : 37748736 ≤ f.eval 0 := by
  obtain ⟨r,rfl⟩ := divide h16 h32 h64 h128
  exact (constant h0 h36).1

theorem critical {f : ℤ[X]} (h0 : 0 < f.eval 0) (h36 : (36 : ℤ) ∣ f.eval 0)
    (h1 : f.eval 1 = 0) (h16 : f.eval 16 = 0) (h32 : f.eval 32 = 0)
    (h64 : f.eval 64 = 0) (h128 : f.eval 128 = 0)
    (hs : f.eval 0 ≤ 38094968)
    (ha : ∀ j, 0 < j → -38094968 ≤ atIndex f j ∧ atIndex f j + f.eval 0 ≤ 38094968)
    (hb : ∀ j k, 0 < j → 0 < k → j ≠ k →
        atIndex f j + atIndex f k + f.eval 0 ≤ 38094968) :
    atIndex f 3 = 346000 ∧ atIndex f 5 = 232 := by
  obtain ⟨r,rfl⟩ := divide h16 h32 h64 h128
  obtain ⟨he,hr0⟩ := (constant h0 h36).2 hs
  have hn : r.eval 1 = 0 := by
    simp only [product, eval_mul, eval_sub, eval_X, eval_C] at h1
    omega
  have hz : r ≠ 0 := fun hz => by simp [hz,atIndex] at hr0
  have h₀ : r.coeff 0 = 9 := by simpa [atIndex] using hr0
  have hl : 1 ≤ r.natDegree := by
    by_contra h
    rw [eval_eq_sum_range, show r.natDegree = 0 by omega] at hn
    simp [h₀] at hn
  have high (j : ℤ) (hj : (r.natDegree:ℤ) < j) : atIndex r j = 0 := by
    simp only [atIndex, if_neg (show ¬j < 0 by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have last (h : (r.natDegree:ℤ) = 1) : atIndex r 1 = -9 := by
    rw [eval_eq_sum_range, show r.natDegree = 1 by omega] at hn
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, one_pow, mul_one,
      zero_add, h₀] at hn
    have hh : atIndex r 1 = r.coeff 1 := by simp [atIndex]
    omega
  have hne : atIndex r r.natDegree ≠ 0 := by
    simpa [atIndex,coeff_natDegree] using (leadingCoeff_ne_zero.mpr hz)
  obtain ⟨hl2,hr1,hr2⟩ := FourCoefficients.equality
    (atIndex r) (atIndex (product r)) r.natDegree (by omega) hne hr0
    (fun j hj => by simp [atIndex,hj]) high last (coefficients r)
    (fun j hj => by specialize ha j hj; omega)
    (fun j k hj hk hjk => by specialize hb j k hj hk hjk; omega)
  constructor
  · rw [coefficients, high 3 (by omega)]
    change 4194304 * 0 - 491520 * atIndex r 2 + 17920 * atIndex r 1 -
      240 * atIndex r 0 + atIndex r (-1) = 346000
    rw [hr2,hr1,hr0, show atIndex r (-1) = 0 by simp [atIndex]]
    decide
  · rw [coefficients,high 5 (by omega),high (5-1) (by omega),high (5-2) (by omega)]
    change 4194304 * 0 - 491520 * 0 + 17920 * 0 - 240 * atIndex r 2 + atIndex r 1 = 232
    rw [hr2,hr1]
    decide

theorem large {f : ℤ[X]} (h0 : 0 < f.eval 0) (h36 : (36 : ℤ) ∣ f.eval 0)
    (h1 : f.eval 1 = 0) (h16 : f.eval 16 = 0) (h32 : f.eval 32 = 0)
    (h64 : f.eval 64 = 0) (h128 : f.eval 128 = 0)
    (hs : f.eval 0 < 38094968)
    (ha : ∀ j, 0 < j → -38094968 < atIndex f j ∧ atIndex f j + f.eval 0 < 38094968)
    (hb : ∀ j k, 0 < j → 0 < k → j ≠ k →
        atIndex f j + atIndex f k + f.eval 0 < 38094968) : False := by
  have hm := multiple h0 h36 h16 h32 h64 h128
  obtain ⟨h3,h5⟩ := critical h0 h36 h1 h16 h32 h64 h128 hs.le
    (fun j hj => ⟨(ha j hj).1.le,(ha j hj).2.le⟩)
    (fun j k hj hk hne => (hb j k hj hk hne).le)
  specialize hb 3 5 (by decide) (by decide) (by decide)
  omega

#print axioms coefficients
#print axioms divide
#print axioms multiple
#print axioms critical
#print axioms large
end FourRoots
