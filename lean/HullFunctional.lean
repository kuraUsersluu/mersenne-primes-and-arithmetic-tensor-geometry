import HullFixed
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairing an input space with the kernel of a decoder

For a functional f on L, the pairing is f(X(v) u) with u in the output
kernel. Its left and right kernels have dimensions differing by one.
On the left kernel the functionals f(X(v) ·) factor through the decoder.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]

local notation "𝕜" => ZMod 2
local notation "B" => Fin n → ZMod 2

variable (X : (Fin n → ZMod 2) →ₗ[𝕜] L) (D : L →ₗ[𝕜] (Fin n → ZMod 2)) (f : L →ₗ[𝕜] 𝕜)

def pairedFunctional : L →ₗ[𝕜] Dual 𝕜 (B) where
  toFun u := (f.comp (LinearMap.mulRight 𝕜 u)).comp X
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change f (X w * (u + v)) = f (X w * u) + f (X w * v)
    rw [mul_add,map_add]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro w
    change f (X w * (c • u)) = c • f (X w * u)
    rw [mul_smul_comm,map_smul]

def eligible : Submodule 𝕜 (B) :=
  ((LinearMap.ker D).map (pairedFunctional X f)).dualCoannihilator

def rightKernel : Submodule 𝕜 L :=
  LinearMap.ker D ⊓ LinearMap.ker (pairedFunctional X f)

theorem mem_eligible {v : B} :
    v ∈ eligible X D f ↔ ∀ u ∈ LinearMap.ker D, f (X v * u) = 0 := by
  rw [eligible,mem_dualCoannihilator]
  constructor
  · exact fun h u hu => h _ ⟨u,hu,rfl⟩
  · rintro h _ ⟨u,hu,rfl⟩
    exact h u hu

theorem mem_rightKernel {u : L} :
    u ∈ rightKernel X D f ↔ D u = 0 ∧ ∀ v, f (X v * u) = 0 := by
  constructor
  · exact fun h => ⟨h.1,fun v => LinearMap.congr_fun
      (show pairedFunctional X f u = 0 from h.2) v⟩
  · intro h
    refine ⟨h.1,?_⟩
    change pairedFunctional X f u = 0
    apply LinearMap.ext
    intro v
    exact h.2 v

theorem kernel_dimensions [FiniteDimensional 𝕜 L]
    (hd : finrank 𝕜 (LinearMap.ker D) = n+1) :
    finrank 𝕜 (rightKernel X D f) = finrank 𝕜 (eligible X D f) + 1 := by
  have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq
    ((LinearMap.ker D).map (pairedFunctional X f))
  have hb := dimension_map_kernel (pairedFunctional X f) (LinearMap.ker D)
  rw [coordinate_rank] at ha
  unfold rightKernel eligible
  omega

def coordinatesAt : (B) →ₗ[𝕜] (B) where
  toFun v i := f (X v * (X (Pi.single i 1) * X 1))
  map_add' := by
    intro v w
    funext i
    simp only [map_add,add_mul,Pi.add_apply]
  map_smul' := by
    intro r v
    funext i
    simp only [map_smul,smul_mul_assoc,Pi.smul_apply,RingHom.id_apply]

variable (h : ∀ u v, D (X u * X v) = u * v)

include h

theorem evaluate_factored {v : B} (hv : v ∈ eligible X D f) (u : L) :
    f (X v * u) = ∑ i, D u i * coordinatesAt X f v i := by
  have hz : u - X (D u) * X 1 ∈ LinearMap.ker D := by
    change D (u - X (D u) * X 1) = 0
    rw [map_sub,h,mul_one,sub_self]
  have he := (mem_eligible X D f).mp hv _ hz
  rw [mul_sub,map_sub,sub_eq_zero] at he
  rw [he]
  have hexp : D u = ∑ i, D u i • (Pi.single i 1 : B) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  conv_lhs => rw [hexp]
  rw [map_sum,Finset.sum_mul,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  rfl

theorem evaluate_column {v : B} (hv : v ∈ eligible X D f) (w : B) (j : Fin n) :
    f (X v * (X w * X (Pi.single j 1))) = coordinatesAt X f v j * w j := by
  rw [evaluate_factored X D f h hv, h, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

theorem coordinate_relation :
    ∀ v ∈ eligible X D f, ∀ w ∈ eligible X D f,
      coordinatesAt X f v * w = coordinatesAt X f w * v := by
  intro v hv w hw
  funext j
  rw [Pi.mul_apply,Pi.mul_apply,← evaluate_column X D f h hv w j,
    ← evaluate_column X D f h hw v j,mul_left_comm]

theorem input_injective : Function.Injective X := by
  intro v w he
  have h₁ := h v 1
  rw [he, h, mul_one, mul_one] at h₁
  exact h₁.symm

theorem coordinates_rank (hf : f ≠ 0) :
    finrank 𝕜 ((eligible X D f).map (coordinatesAt X f)) = finrank 𝕜 (eligible X D f) := by
  let V := eligible X D f
  let g := (coordinatesAt X f).domRestrict V
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro v hv
    apply Subtype.ext
    by_contra hn
    have hx : X v.val ≠ 0 := by
      intro he
      exact hn (input_injective X D h (he.trans (map_zero X).symm))
    apply hf
    ext z
    have he := evaluate_factored X D f h v.property (z / X v.val)
    rw [mul_div_cancel₀ _ hx, show coordinatesAt X f v.val = 0 from hv] at he
    simpa using he
  have hdim := LinearMap.finrank_range_of_inj hg
  unfold g at hdim
  rw [LinearMap.range_domRestrict] at hdim
  exact hdim

#print axioms kernel_dimensions
#print axioms evaluate_factored
#print axioms coordinate_relation
#print axioms coordinates_rank

end BinaryHull
