import DiagonalCRTShell
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# The number and size of the integer labels

Count vectors by their squared norm before choosing the multiplier.
The estimate on the largest label uses only the upper bound on the
sampled primes and the coordinate bound on the vectors.
-/

namespace Zhou.DiagonalCRT

open Finset

/-- A largest sphere in the box of side d in H dimensions has at least
d^H / (H(d-1)² + 1) points. We clear the denominator. -/
theorem large_sphere (H d : ℕ) :
    ∃ N : ℕ, d^H ≤ (H * (d-1)^2 + 1) * N ∧ N ≤ d^H ∧
      ∃ a : Fin N → Fin H → ℕ, Function.Injective a ∧
        (∀ i x, a i x < d) ∧ ∀ i j, (∑ x, (a i x)^2) = ∑ x, (a j x)^2 := by
  let box := (univ : Finset (Fin H → Fin d))
  let w := fun f : Fin H → Fin d => ∑ x, (f x).val^2
  let t := range (H * (d-1)^2 + 1)
  have hw : (box : Set (Fin H → Fin d)).MapsTo w t := by
    intro f _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      w f ≤ ∑ _ : Fin H, (d-1)^2 := by
        exact sum_le_sum fun x _ => Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (f x).isLt) _
      _ = H * (d-1)^2 := by rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have hbox : box.card = d^H := by
    rw [show box = univ from rfl, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  let sphere := fun k => box.filter (fun f => w f = k)
  obtain ⟨k, _, hmax⟩ := exists_max_image t (fun j => (sphere j).card)
    (show t.Nonempty from ⟨0, mem_range.mpr (Nat.succ_pos _)⟩)
  have hsize : d^H ≤ (H * (d-1)^2 + 1) * (sphere k).card := by
    calc
      d^H = box.card := hbox.symm
      _ = ∑ j ∈ t, (sphere j).card := card_eq_sum_card_fiberwise hw
      _ ≤ ∑ _ ∈ t, (sphere k).card := sum_le_sum hmax
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, show t.card = _ from card_range _]
  let e : Fin (sphere k).card ≃ ↥(sphere k) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (sphere k))).symm
  have hnorm (i : Fin (sphere k).card) : w (e i).val = k :=
    (mem_filter.mp (e i).property).2
  refine ⟨(sphere k).card, hsize, (card_le_card (filter_subset _ _)).trans_eq hbox,
    fun i x => ((e i).val x).val, ?_, fun i x => ((e i).val x).isLt, ?_⟩
  · intro i j he
    exact e.injective (Subtype.ext (funext fun x => Fin.ext (congrFun he x)))
  · exact fun i j => (hnorm i).trans (hnorm j).symm

theorem label_bound {H d U : ℕ} {u f : Fin H → ℕ} (hU : 1 ≤ U)
    (hu : ∀ x, u x ≤ U) (hf : ∀ x, f x < d) :
    label u f ^ 12 ≤ U ^ (12 * (d-1) * H) := by
  have h : label u f ≤ ∏ _ : Fin H, U^(d-1) := by
    exact prod_le_prod' fun x _ => (Nat.pow_le_pow_left (hu x) (f x)).trans
      (Nat.pow_le_pow_right hU (Nat.le_sub_one_of_lt (hf x)))
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at h
  apply (Nat.pow_le_pow_left h 12).trans_eq
  rw [← pow_mul]
  congr 1
  ac_rfl

theorem label_odd {κ : Type*} [Fintype κ] {u : κ → ℕ}
    (hu : ∀ x, Odd (u x)) (f : κ → ℕ) :
    Odd (label u f ^ 12) :=
  Nat.coprime_two_left.mp
    ((label_coprime (fun x => Nat.coprime_two_left.mpr (hu x)) f).pow_right 12)

theorem Separated.injective {ι : Type*} {G : Finset ℕ} {p : ℕ → ℕ} {r s : ι → ℕ}
    (hsep : Separated G p r s) (hG : G.Nonempty) :
    Function.Injective r ∧ Function.Injective s := by
  obtain ⟨q, hq⟩ := hG
  constructor
  · intro i j he
    exact (hsep q hq i j j (by rw [he])).1
  · intro i j he
    exact (hsep q hq i j i (by rw [he])).1

#print axioms large_sphere
#print axioms label_bound
#print axioms label_odd
#print axioms Separated.injective

end Zhou.DiagonalCRT
