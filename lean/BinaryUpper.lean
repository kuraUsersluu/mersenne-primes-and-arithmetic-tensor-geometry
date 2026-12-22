import BinaryNormalize
import BinaryCoordinates
import BinaryEqual
import BinaryShared
import BinaryCross

/-!
# The even-degree obstruction over the binary field

For every n ≥ 6, multiplication in a binary extension of degree 2n
has subrank at most n − 1. The two input maps can be different.
-/

namespace BinarySubrank

open Module

variable {L : Type} [Field L] [Algebra (ZMod 2) L] [CharP L 2]
  [FiniteDimensional (ZMod 2) L]

theorem Lists.impossible {J : Type} [Fintype J] [DecidableEq J]
    {φ : L →ₗ[ZMod 2] ZMod 2} {x y z : J → L} (h : Lists φ x y z)
    (hn : 5 ≤ Fintype.card J) (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2) :
    False := by
  have hyz : space (ZMod 2) y ≠ space (ZMod 2) z := h.equal_spans hn hd
  have hxz : space (ZMod 2) x ≠ space (ZMod 2) z := h.swap12.equal_spans hn hd
  have hxy : space (ZMod 2) x ≠ space (ZMod 2) y := h.cycle.cycle.equal_spans hn hd
  have ha (i : J) : x i ∉ space (ZMod 2) y := by
    intro hi
    have hy := h.common_entry hn hd hxy hxz hyz hi
    have hz := h.swap23.common_entry hn hd hxz hxy hyz.symm
      (h.in_third hd hxy (in_space _ x i) hi)
    exact h.no_shared hd (by omega) hyz hxz hy hz
  obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  exact h.cross_impossible hn hd (h.outside_pair hd hxz ha) (x j - y j)
    (fun i => h.same_differences hn hd hxy hxz hyz (ha i) (ha j))

theorem no_diagonal {m : ℕ} (hm : 5 ≤ m) (hd : finrank (ZMod 2) L = 2*m + 2) :
    ¬ OddMultiplication.Attains (ZMod 2) L m := by
  intro hw
  obtain ⟨φ,x,y,z,h⟩ := normalized_lists hw
  exact h.impossible (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])

/-- An upper bound for independent lists of any length t. -/
theorem even_upper {n t : ℕ} (hn : 6 ≤ n) (hd : finrank (ZMod 2) L = 2*n)
    (x y : Fin t → L) (D : Fin t → L →ₗ[ZMod 2] ZMod 2)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0) :
    t ≤ n - 1 := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ m =>
    let e : Option (Fin m) ≃ Fin (m+1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_fin])
    have he : OddMultiplication.Attains (ZMod 2) L m := by
      refine ⟨x ∘ e,y ∘ e,D ∘ e,?_⟩
      intro i j k
      simpa only [Function.comp_apply,e.injective.eq_iff] using h (e i) (e j) (e k)
    have hu := OddMultiplication.upper he
    by_contra hlt
    exact no_diagonal (by omega) (by omega) he

/-- The vector identity for arbitrary linear input maps implies the same bound. -/
theorem even_maps_upper {n t : ℕ} (hn : 6 ≤ n) (hd : finrank (ZMod 2) L = 2*n)
    (X Y : (Fin t → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin t → ZMod 2))
    (h : ∀ u v, D (X u * Y v) = u * v) : t ≤ n - 1 := by
  let e (i : Fin t) : Fin t → ZMod 2 := fun k => if i = k then 1 else 0
  apply even_upper hn hd (X ∘ e) (Y ∘ e) (fun k => (LinearMap.proj k).comp D)
  intro i j k
  change D (X (e i) * Y (e j)) k = _
  rw [h,Pi.mul_apply]
  simp only [e]
  split_ifs <;> simp_all

#print axioms Lists.impossible
#print axioms no_diagonal
#print axioms even_upper
#print axioms even_maps_upper

end BinarySubrank
