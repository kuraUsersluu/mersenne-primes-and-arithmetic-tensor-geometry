import FourMass

/-!
# Polynomial coefficients on finite lists of indices

The order of a list does not matter for the bounds. For evaluation we
use the consecutive indices from zero through a specified degree.
-/

open Polynomial Finset FourFixed FourRoots PowerMoments FourMass
namespace FourLists

theorem high (p : ℤ[X]) (j : ℤ) (hj : (p.natDegree:ℤ) < j) :
    atIndex p j = 0 := by
  rw [atIndex,if_neg (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem eval (p : ℤ[X]) (y : ℤ) (m : ℤ) (hm : 0 ≤ m)
    (hz : ∀ j : ℤ, m < j → atIndex p j = 0) :
    ((List.range (m.toNat+1)).map (fun i : ℕ => atIndex p i * y^i)).sum = p.eval y := by
  have hn : p.natDegree < m.toNat+1 := by
    by_contra h
    have hp : p ≠ 0 := by
      rintro rfl
      simp at h
    have hx := hz p.natDegree (by omega)
    rw [at_nat, coeff_natDegree] at hx
    exact (leadingCoeff_ne_zero.mpr hp) hx
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, eval_eq_sum_range' hn]
  simp only [at_nat]

theorem one (p : ℤ[X]) (m : ℤ) (hm : 0 ≤ m)
    (hz : ∀ j : ℤ, m < j → atIndex p j = 0) :
    ((List.range (m.toNat+1)).map (fun i : ℕ => atIndex p i)).sum = p.eval 1 := by
  simpa only [one_pow,mul_one] using eval p 1 m hm hz

theorem upper (xs : Data) (js : List ℤ) (hd : js.Nodup) (hp : ∀ i ∈ js, 0 < i) :
    (js.map (atIndex (record xs))).sum ≤ (moment xs 0:ℤ)-ones xs := by
  rw [← List.sum_toFinset _ hd]
  induction xs with
  | nil => simp [record,atIndex,moment,ones]
  | cons p xs ih =>
    rcases p with ⟨r,b⟩
    have e : (∑ j ∈ js.toFinset, atIndex (record ((r,b)::xs)) j) =
        ∑ j ∈ js.toFinset, ((if j = r then (b:ℤ) else 0) + atIndex (record xs) j) := by
      exact sum_congr rfl fun j hj => step _ _ _ _ (hp j (List.mem_toFinset.mp hj))
    change (∑ j ∈ js.toFinset, atIndex (record xs) j) ≤ (moment xs 0:ℤ)-ones xs at ih
    rw [e,sum_add_distrib, sum_ite_eq',moment,ones,pow_zero,mul_one]
    split_ifs with hj hr
    · have := hp _ (List.mem_toFinset.mp hj)
      omega
    all_goals omega

theorem sum_le {f g : ℤ → ℤ} {js : List ℤ}
    (h : ∀ i ∈ js, f i ≤ g i) : (js.map f).sum ≤ (js.map g).sum := by
  induction js with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem diff_upper (xs ys : Data) (js : List ℤ)
    (hd : js.Nodup) (hp : ∀ i ∈ js, 0 < i) :
    (js.map (atIndex (record xs - record ys))).sum ≤ (moment xs 0:ℤ)-ones xs := by
  refine le_trans (sum_le ?_) (upper xs js hd hp)
  intro i hi
  rw [at_sub]
  exact sub_le_self _ (mass ys i (hp i hi)).1

#print axioms eval
#print axioms one
#print axioms upper
#print axioms diff_upper
end FourLists
