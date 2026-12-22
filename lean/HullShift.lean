import ProductDimension
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Intersections of translates of a binary input space

Let U be the range of an input map of size n used in both slots.
If z is different from 0 and 1, no nonzero chain a, za, z²a, z³a lies
in U. Counting first the two-term chains and then the three-term chains
gives 3 dim(U ∩ zU) ≤ 2n. For n ≥ 7 two different nonzero translates
together span at least n + 3 dimensions.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
  (X : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
  (h : ∀ u v, D (X u * X v) = u * v)

private theorem middle_bits : ∀ u v w t : ZMod 2,
    u * w = v * v → v * t = w * w → v = w := by decide

include h

theorem input_rank : finrank (ZMod 2) (LinearMap.range X) = n := by
  have hinj : Function.Injective X := by
    intro u v hu
    have he := h u 1
    rw [hu, h, mul_one, mul_one] at he
    exact he.symm
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

theorem four_chain {z a : L} (hz : z ≠ 0) (h1 : z ≠ 1)
    (ha : a ∈ LinearMap.range X)
    (hb : z * a ∈ LinearMap.range X)
    (hc : z * (z * a) ∈ LinearMap.range X)
    (hd : z * (z * (z * a)) ∈ LinearMap.range X) : a = 0 := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  obtain ⟨t, ht⟩ := hd
  have he : u * w = v * v := by
    rw [← h, ← h, hu, hw, hv]
    congr 1
    ring
  have hf : v * t = w * w := by
    rw [← h, ← h, hv, ht, hw]
    congr 1
    ring
  have hmid : v = w := by
    funext i
    exact middle_bits (u i) (v i) (w i) (t i) (congrFun he i) (congrFun hf i)
  rw [← hmid, hv] at hw
  have heq : a = z * a := mul_left_cancel₀ hz hw
  by_contra ha0
  exact h1 (mul_right_cancel₀ ha0 (heq.symm.trans (one_mul a).symm))

variable [FiniteDimensional (ZMod 2) L]

/-- In a common binary input space of dimension n, a nontrivial
translate intersects the original space in dimension at most 2n/3. -/
theorem intersection_bound {z : L} (hz : z ≠ 0) (h1 : z ≠ 1) :
    3 * finrank (ZMod 2) ↥(LinearMap.range X ⊓
      (LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) z)) ≤ 2 * n := by
  let U := LinearMap.range X
  let f := LinearMap.mulLeft (ZMod 2) z
  let S := U ⊓ U.comap f
  let Z := S ⊓ S.comap f
  have hs : S ⊔ S.map f ≤ U := by
    refine sup_le inf_le_left ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ha.2
  have ht : Z ⊔ Z.map f ≤ S := by
    refine sup_le inf_le_left ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ha.2
  have hzero : Z ⊓ Z.comap f = ⊥ := by
    apply bot_unique
    intro a ha
    change a = 0
    exact four_chain X D h hz h1 ha.1.1.1 ha.1.1.2 ha.1.2.2 ha.2.2.2
  have hU : finrank (ZMod 2) U = n := input_rank X D h
  have hS := shift_sum S S hz
  have hZ := shift_sum Z Z hz
  change finrank (ZMod 2) ↥(S ⊔ S.map f) + finrank (ZMod 2) Z =
    finrank (ZMod 2) S + finrank (ZMod 2) S at hS
  change finrank (ZMod 2) ↥(Z ⊔ Z.map f) + finrank (ZMod 2) ↥(Z ⊓ Z.comap f) =
    finrank (ZMod 2) Z + finrank (ZMod 2) Z at hZ
  rw [hzero, finrank_bot] at hZ
  have hs' := finrank_mono hs
  have ht' := finrank_mono ht
  rw [inf_comm, map_inf_eq_map_inf_comap, translate_dim _ hz]
  change 3 * finrank (ZMod 2) S ≤ 2 * n
  omega

/-- The lower bound needs only the two nonzero distinct multipliers. -/
theorem pair_sum_growth {a b : L} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    4 * n ≤ 3 * finrank (ZMod 2) ↥((LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) a) ⊔
      (LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) b)) := by
  let U := LinearMap.range X
  let z := b / a
  have hz : z ≠ 0 := div_ne_zero hb0 ha0
  have h1 : z ≠ 1 := fun he => hab ((div_eq_one_iff_eq ha0).mp he).symm
  have hd := finrank_sup_add_finrank_inf_eq U (U.map (LinearMap.mulLeft (ZMod 2) z))
  have hu : finrank (ZMod 2) U = n := input_rank X D h
  rw [translate_dim _ hz, hu] at hd
  have hi := intersection_bound X D h hz h1
  have hs : 4 * n ≤ 3 * finrank (ZMod 2) ↥(U ⊔ U.map (LinearMap.mulLeft (ZMod 2) z)) := by
    unfold U at *
    omega
  have he : (LinearMap.mulLeft (ZMod 2) a).comp (LinearMap.mulLeft (ZMod 2) z) =
      LinearMap.mulLeft (ZMod 2) b := by
    ext x
    change a * (b / a * x) = b * x
    rw [← mul_assoc, mul_div_cancel₀ _ ha0]
  rw [← translate_dim _ ha0, Submodule.map_sup, ← Submodule.map_comp, he] at hs
  exact hs

theorem pair_sum_bound (hn : 7 ≤ n) {a b : L} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    n + 3 ≤ finrank (ZMod 2) ↥((LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) a) ⊔
      (LinearMap.range X).map (LinearMap.mulLeft (ZMod 2) b)) := by
  have := pair_sum_growth X D h ha0 hb0 hab
  omega

#print axioms pair_sum_growth
#print axioms input_rank
#print axioms four_chain
#print axioms intersection_bound
#print axioms pair_sum_bound

end BinaryHull
