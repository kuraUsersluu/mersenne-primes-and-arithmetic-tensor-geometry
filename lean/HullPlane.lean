import HullPlaneSpan
import HullPlaneRows
import HullColors

/-!
# The common functional gives an impossible array in a binary plane

Omit one of the n columns. The remaining n − 1 indices carry the
projected product array. Each row spans, each pair of rows differs
away from their own positions, and every quadruple satisfies the
pairing identity. These conditions are incompatible for n ≥ 7.
-/

namespace BinaryHull

open Module Submodule

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)
  (hn : 7 ≤ n) (hd : finrank K L = 2 * n + 1)

namespace Plane

include h hn in
theorem row_difference (j : Fin n) (s t : {i : Fin n // i ≠ j}) (hst : s ≠ t) :
    ∃ i : {i : Fin n // i ≠ j}, i ≠ s ∧ i ≠ t ∧ entry X D h j s i ≠ entry X D h j t i := by
  have hst' : s.val ≠ t.val := fun he => hst (Subtype.ext he)
  obtain ⟨i, his, hit, hi⟩ := distinguish X D h hn j hst'
  have hij : i ≠ j := by
    intro he
    subst i
    apply hi
    refine ⟨column X s - column X t, (LinearMap.range X).sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩, ?_⟩
    exact mul_comm _ _
  refine ⟨⟨i, hij⟩, fun he => his (congrArg Subtype.val he),
    fun he => hit (congrArg Subtype.val he), ?_⟩
  intro he
  have he' := congrArg Subtype.val he
  change (entry X D h j s i).val = (entry X D h j t i).val at he'
  rw [entry_val X D h j his.symm, entry_val X D h j hit.symm, ← sub_eq_zero,
    ← map_sub, ← sub_mul, cut_eq_zero] at he'
  exact hi he'.1

#print axioms row_difference

end Plane

variable (M : L →ₗ[K] K)
  (hm : ∀ (i : Fin n) (w : L), M (column X i * w) = D w i)

include h hn hd hm in
theorem common_form_impossible : False := by
  let j : Fin n := ⟨0, by omega⟩
  have hc : 6 ≤ Fintype.card {i : Fin n // i ≠ j} := by
    change 6 ≤ Fintype.card {i : Fin n // ¬i = j}
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = j), Fintype.card_subtype_eq,
      Fintype.card_fin]
    omega
  refine colors_impossible_ge hc (Plane.plane_rank X D h hn hd j)
    (Plane.form X D M j) (fun s t => Plane.entry X D h j s t)
    (Plane.form_symmetric X D M j) (fun s t => Plane.entry_symmetric X D h j s t)
    (Plane.row_spans X D h hn hd M hm j) (Plane.row_difference X D h hn j) ?_
  intro k i m l hki hkm _ _ hil hml
  exact Plane.four X D h M hm j (fun he => hki (Subtype.ext he))
    (fun he => hkm (Subtype.ext he)) (fun he => hil (Subtype.ext he))
    (fun he => hml (Subtype.ext he))

#print axioms common_form_impossible

end BinaryHull
