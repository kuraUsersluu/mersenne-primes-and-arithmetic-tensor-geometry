import HullPairSpace
import BinaryDimensions

/-!
# Three lists for a binary multiplication

Represent the output forms by a third linear map using any functional
taking value one at one. A cyclic permutation preserves the identity.
Rescaling the lists is compensated by rescaling the functional.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull BinarySubrank

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

structure Triple (X Y Z : (Fin n → K) →ₗ[K] L) (f : L →ₗ[K] K) : Prop where
  tri : ∀ u v w, f (X u * Y v * Z w) = ∑ i, u i * v i * w i

def scale (a : L) (X : (Fin n → K) →ₗ[K] L) :=
  (LinearMap.mulLeft K a).comp X

theorem scale_apply (a : L) (X : (Fin n → K) →ₗ[K] L) (u) : scale a X u = a * X u :=
  rfl

theorem scale_range (a : L) (X : (Fin n → K) →ₗ[K] L) :
    LinearMap.range (scale a X) = (LinearMap.range X).map (LinearMap.mulLeft K a) :=
  LinearMap.range_comp _ _

theorem scale_injective {a : L} (ha : a ≠ 0) {X : (Fin n → K) →ₗ[K] L}
    (hx : Function.Injective X) : Function.Injective (scale a X) :=
  fun _ _ he => hx (mul_left_cancel₀ ha he)

theorem column_scale (a : L) (X : (Fin n → K) →ₗ[K] L) (i : Fin n) :
    column (scale a X) i = a * column X i := rfl

def output (f : L →ₗ[K] K) (Z : (Fin n → K) →ₗ[K] L) : L →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => f.comp (LinearMap.mulRight K (column Z i))

theorem of_maps [FiniteDimensional K L] (hn : 1 ≤ n)
    (X Y : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
    (h : ∀ u v, D (X u * Y v) = u * v) :
    ∃ Z f, Triple X Y Z f := by
  let i : Fin n := ⟨0,hn⟩
  let f := ((LinearMap.proj i).comp D).comp (LinearMap.mulLeft K (X 1 * Y 1))
  have hf : f 1 = 1 := by
    change D (X 1 * Y 1 * 1) i = 1
    rw [mul_one,h,mul_one,Pi.one_apply]
  let z (i : Fin n) := (duality f hf).symm ((LinearMap.proj i).comp D)
  have hz (u : L) (j : Fin n) : f (u * z j) = D u j := by
    rw [mul_comm,← duality_apply f hf]
    unfold z
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let Z : (Fin n → K) →ₗ[K] L := {
    toFun := fun w => ∑ j, w j • z j
    map_add' := by
      intro u v
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨Z,f,⟨?_⟩⟩
  intro u v w
  change f (X u * Y v * ∑ j, w j • z j) = _
  rw [Finset.mul_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm,map_smul,hz,h,Pi.mul_apply,smul_eq_mul,mul_comm]

namespace Triple

variable {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K} (h : Triple X Y Z f)
include h

theorem swap : Triple Y X Z f := by
  constructor
  intro u v w
  rw [mul_comm (Y u), h.tri]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (v i)]

theorem cycle : Triple Y Z X f := by
  constructor
  intro u v w
  rw [mul_comm,← mul_assoc, h.tri]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_comm]

theorem rescale {a b c : L} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Triple (scale a X) (scale b Y) (scale c Z)
      (f.comp (LinearMap.mulLeft K (a*b*c)⁻¹)) := by
  constructor
  intro u v w
  change f ((a*b*c)⁻¹ * (a * X u * (b * Y v) * (c * Z w))) = _
  rw [show a * X u * (b * Y v) * (c * Z w) = a*b*c * (X u * Y v * Z w) by ring,
    inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero ha hb) hc),h.tri]

theorem on_column (u v : Fin n → K) (i : Fin n) :
    f (X u * Y v * column Z i) = u i * v i := by
  rw [column,h.tri,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem decode (u v : Fin n → K) : output f Z (X u * Y v) = u*v := by
  funext i
  exact h.on_column u v i

theorem injective : Function.Injective X := by
  intro u v he
  have hm := h.decode u 1
  rw [he,h.decode,mul_one,mul_one] at hm
  exact hm.symm

theorem rank : finrank K (LinearMap.range X) = n := by
  rw [LinearMap.finrank_range_of_inj h.injective,Module.finrank_pi,Fintype.card_fin]

theorem nonzero (i : Fin n) : column X i ≠ 0 := by
  intro he
  have hv := h.injective (show X (Pi.single i 1) = X 0 from he.trans (map_zero X).symm)
  have := congrFun hv i
  simp at this

#print axioms swap
#print axioms cycle
#print axioms rescale
#print axioms on_column
#print axioms decode
#print axioms injective
#print axioms rank
#print axioms nonzero

end Triple

#print axioms of_maps
#print axioms scale_injective
#print axioms scale_range

end BinaryAnchor
