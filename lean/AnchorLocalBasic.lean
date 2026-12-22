import BinaryDimensions
import ProductProjection

/-!
# The three lists after normalization at a fixed index

The distinguished input is 1. We keep the other m coordinates as
linear maps X, Y and Z. A coordinate of one input can be read by
pairing that input with the matching columns of the other two lists.
-/

namespace BinaryAnchor

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}

/-- Conditions on the m coordinates left after normalizing one column. -/
structure LocalData (X Y Z : (Fin m → K) →ₗ[K] L) (f : L →ₗ[K] K) : Prop where
  one : f 1 = 1
  x0 : ∀ u, f (X u) = 0
  y0 : ∀ v, f (Y v) = 0
  z0 : ∀ w, f (Z w) = 0
  xy : ∀ u v, f (X u * Y v) = 0
  xz : ∀ u w, f (X u * Z w) = 0
  yz : ∀ v w, f (Y v * Z w) = 0
  tri : ∀ u v w, f (X u * Y v * Z w) = ∑ i, u i * v i * w i

namespace LocalData

variable (h : LocalData X Y Z f)

/-- The i-th remaining column. -/
def axis (X : (Fin m → K) →ₗ[K] L) (i : Fin m) : L := X (Pi.single i 1)

/-- An extension of the coordinate map from the image to the whole field. -/
noncomputable def coeff (X : (Fin m → K) →ₗ[K] L) : L →ₗ[K] (Fin m → K) := X.leftInverse

include h

theorem swap12 : LocalData Y X Z f := by
  refine ⟨h.one, h.y0, h.x0, h.z0, fun u v => by rw [mul_comm, h.xy], h.yz, h.xz, ?_⟩
  intro u v w
  rw [mul_comm (Y u), h.tri]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (v i)]

theorem swap23 : LocalData X Z Y f := by
  refine ⟨h.one, h.x0, h.z0, h.y0, h.xz, h.xy, fun u v => by rw [mul_comm, h.yz], ?_⟩
  intro u v w
  rw [mul_right_comm, h.tri]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm]

theorem cycle : LocalData Y Z X f := h.swap12.swap23

theorem read_last (u v : Fin m → K) (i : Fin m) :
    f (X u * Y v * axis Z i) = u i * v i := by
  rw [axis, h.tri, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem read_first (i : Fin m) (v w : Fin m → K) :
    f (axis X i * Y v * Z w) = v i * w i := by
  rw [mul_assoc, mul_comm, h.cycle.read_last]

theorem read_pair (u : Fin m → K) (i : Fin m) :
    f (X u * axis Y i * axis Z i) = u i := by
  rw [show axis Y i = Y (Pi.single i 1) from rfl, h.read_last]
  simp

theorem injective : Function.Injective X := by
  intro u v he
  funext i
  rw [← h.read_pair u i, ← h.read_pair v i, he]

theorem rank : finrank K (LinearMap.range X) = m := by
  rw [LinearMap.finrank_range_of_inj h.injective, Module.finrank_pi, Fintype.card_fin]

theorem coeff_apply (u : Fin m → K) : coeff X (X u) = u :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h.injective) u

theorem reconstruct {a : L} (ha : a ∈ LinearMap.range X) : X (coeff X a) = a := by
  obtain ⟨u, rfl⟩ := ha
  rw [h.coeff_apply]

theorem coordinate {a : L} (ha : a ∈ LinearMap.range X) (i : Fin m) :
    coeff X a i = f (a * axis Y i * axis Z i) := by
  obtain ⟨u, rfl⟩ := ha
  rw [h.coeff_apply, h.read_pair]

theorem cross {a b : L} (ha : a ∈ LinearMap.range X) (ha' : a ∈ LinearMap.range Y)
    (hb : b ∈ LinearMap.range X) (hb' : b ∈ LinearMap.range Y) (i : Fin m) :
    coeff X a i * coeff Y b i = coeff X b i * coeff Y a i := by
  rw [← h.read_last _ _ i, ← h.read_last (coeff X b) _ i, h.reconstruct ha,
    h.swap12.reconstruct hb', h.reconstruct hb, h.swap12.reconstruct ha', mul_comm a]

#print axioms swap12
#print axioms swap23
#print axioms cycle
#print axioms read_last
#print axioms read_first
#print axioms read_pair
#print axioms injective
#print axioms rank
#print axioms coeff_apply
#print axioms reconstruct
#print axioms coordinate
#print axioms cross

end LocalData

end BinaryAnchor
