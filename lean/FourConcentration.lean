import FourLists
import FourShape

/-!
# Concentration after agreement at the four largest orders

The polynomial hypotheses for the coefficient bounds follow from the
size, residue and four replies. We keep the estimate in terms of the
actual difference of the two multiplicities.
-/

open Polynomial FourFixed FourRoots PowerMoments FourMass
namespace FourConcentration

structure Difference (F G : Data) (R : ℤ[X]) : Prop where
  size : moment F 0 = moment G 0
  eqn : record F - record G = product R
  diff : (ones F:ℤ) - ones G = 4194304 * atIndex R 0
  mult : 9 ∣ atIndex R 0
  pos : 0 < atIndex R 0
  zero : R.eval 1 = 0

theorem make {F G : Data} (h : Agree F G) (hne : ones F ≠ ones G)
    (hM : moment F 0 < ones F + 37748736) :
    ∃ R, Difference F G R := by
  let H := record F - record G
  have sample_eq (i : ℕ) (he : moment F i = moment G i) : H.eval (2^i) = 0 := by
    rw [eval_sub,sample,sample,he,sub_self]
  obtain ⟨R,he⟩ := divide (f:=H) (sample_eq 4 h.four) (sample_eq 5 h.five)
    (sample_eq 6 h.six) (sample_eq 7 h.seven)
  have hp : 0 < (ones F:ℤ) - ones G := by
    by_contra hn
    have := mass G 1 (by decide)
    have := h.size
    have := (gap h (by omega)).1
    omega
  have hd : (ones F:ℤ) - ones G = 4194304 * atIndex R 0 := by
    have h0 : H.eval 0 = (ones F:ℤ) - ones G := by rw [eval_sub,sample_zero,sample_zero]
    rw [← h0,he,at_zero]
    simp only [product,eval_mul,eval_sub,eval_X,eval_C]
    ring
  refine ⟨R,h.size,he,hd,?_,by omega,?_⟩
  · have := h.residue
    omega
  · have hx := sample_eq 0 h.size
    rw [pow_zero,he] at hx
    simp only [product,eval_mul,eval_sub,eval_X,eval_C] at hx
    omega

namespace Difference
variable {F G : Data} {R : ℤ[X]} (c : Difference F G R)
include c

theorem degree : 1 ≤ (R.natDegree:ℤ) ∧ atIndex R R.natDegree ≠ 0 := by
  have hr := c.pos
  have hz : R ≠ 0 := fun h => by simp [h,atIndex] at hr
  constructor
  · by_contra hn
    have hh := c.zero
    rw [eval_eq_sum_range,show R.natDegree = 0 by omega] at hh
    simp [atIndex] at hr
    simp at hh
    omega
  · simpa [atIndex,coeff_natDegree] using (leadingCoeff_ne_zero.mpr hz)

theorem sum_zero :
    ((List.range (R.natDegree+1)).map (fun i : ℕ => atIndex R i)).sum = 0 := by
  simpa only [Int.toNat_natCast,c.zero] using FourLists.one R R.natDegree
    (by omega) (FourLists.high R)

theorem bound {k : ℤ} (hk : (moment F 0:ℤ) - ones G < 3720465*(k+1))
    (js : List ℤ) (hn : js.Nodup) :
    -k ≤ (js.map (atIndex R)).sum ∧ (js.map (atIndex R)).sum ≤ k := by
  have h := record_bound c.size
  rw [c.eqn] at h
  have := product_strong R
  have := twice_abs_list c.zero js hn
  have := c.diff
  have := c.pos
  rw [Int.abs_eq_natAbs] at *
  omega

theorem budget {M : ℤ} (hm : (moment F 0:ℤ) - ones F ≤ M)
    (js : List ℤ) (hn : js.Nodup) (hp : ∀ j ∈ js, 0 < j) :
    (js.map (atIndex (product R))).sum ≤ M := by
  rw [← c.eqn]
  exact le_trans (FourLists.diff_upper F G js hn hp) hm

theorem occurs (j : ℤ) (hj : 0 < j) : atIndex (product R) j ≤ atIndex (record F) j := by
  rw [← c.eqn,at_sub]
  exact sub_le_self _ (mass G j hj).1

end Difference

theorem first {F G : Data} (h : Agree F G) (hne : ones F ≠ ones G)
    (ht : ones F < 75497472) (hm : moment F 0 ≤ ones F + 360753) :
    ∃ d : ℤ, 3 ≤ d ∧ d ≤ 6 ∧
      346000 ≤ atIndex (record F) d ∧ 232 ≤ atIndex (record F) (d+2) ∧
      (4 ≤ d → 348169 ≤ atIndex (record F) d) ∧
      (5 ≤ d → 348400 ≤ atIndex (record F) d) := by
  obtain ⟨R,c⟩ := make h hne (by omega)
  have hh := c.diff
  have hp := c.pos
  have he := c.mult
  obtain ⟨hl,hr⟩ := c.degree
  obtain ⟨d,hd,hu,h2,hv⟩ := FourShape.small (atIndex R) (atIndex (product R))
    R.natDegree hl hr (by omega) (fun j hj => by simp [atIndex,hj]) (FourLists.high R)
    (by simpa using c.sum_zero) (coefficients R) (c.bound (k:=10) (by omega))
    (c.budget (M:=360753) (by omega))
  have := c.occurs d (by omega)
  have := c.occurs (d+2) (by omega)
  exact ⟨d,hd,hu,by omega,by omega,by omega,by omega⟩

theorem second {F G : Data} (h : Agree F G) (hne : ones F ≠ ones G)
    (ht : ones F < 113246208) (hm : moment F 0 ≤ ones F + 348625) :
    ∃ d : ℤ, 3 ≤ d ∧ d ≤ 10 ∧
      346000 ≤ atIndex (record F) d ∧ 232 ≤ atIndex (record F) (d+2) ∧
      (d = 10 → 348393 ≤ atIndex (record F) d) := by
  obtain ⟨R,c⟩ := make h hne (by omega)
  have hh := c.diff
  have hp := c.pos
  have he := c.mult
  obtain ⟨hl,hr⟩ := c.degree
  obtain ⟨d,hd,hu,h2,hv,hw⟩ := FourShape.large (atIndex R) (atIndex (product R))
    R.natDegree hl hr (by omega) (fun j hj => by simp [atIndex,hj]) (FourLists.high R)
    (by simpa using c.sum_zero) (coefficients R) (c.bound (k:=20) (by omega))
    (c.budget (M:=348625) (by omega))
  have := c.occurs d (by omega)
  have := c.occurs (d+2) (by omega)
  exact ⟨d,hd,hu,by omega,by omega,by omega⟩

#print axioms make
#print axioms first
#print axioms second
end FourConcentration
