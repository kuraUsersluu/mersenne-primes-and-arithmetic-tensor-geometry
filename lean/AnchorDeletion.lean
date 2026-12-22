import AnchorOverlap
import AnchorLocalBasic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Normalization and removal of one coordinate

Multiplying each list by the inverse of its i-th column makes all three
columns at i equal to one. The remaining vectors are orthogonal in pairs.
Their spans recover each original span on adjoining one.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2

variable {m : ℕ} {L : Type} [Field L] [Algebra K L]

def insertZero (i : Fin (m+1)) : (Fin m → K) →ₗ[K] (Fin (m+1) → K) where
  toFun u := Fin.insertNth (α := fun _ => K) i 0 u
  map_add' u v := by
    funext j
    cases j using Fin.succAboveCases i <;> simp
  map_smul' c u := by
    funext j
    cases j using Fin.succAboveCases i <;> simp

@[simp] theorem insertZero_same (i : Fin (m+1)) (u : Fin m → K) :
    insertZero i u i = 0 := by simp [insertZero]

@[simp] theorem insertZero_other (i : Fin (m+1)) (u : Fin m → K) (j : Fin m) :
    insertZero i u (i.succAbove j) = u j := by simp [insertZero]

def removeColumn (X : (Fin (m+1) → K) →ₗ[K] L) (i : Fin (m+1)) := X.comp (insertZero i)

theorem range_le (X : (Fin (m+1) → K) →ₗ[K] L) (i : Fin (m+1))
    (hi : column X i = 1) :
    LinearMap.range X ≤ span K {(1:L)} ⊔ LinearMap.range (removeColumn X i) := by
  rintro _ ⟨u,rfl⟩
  let v := fun j => u (i.succAbove j)
  have he : u = u i • (Pi.single i 1 : Fin (m+1) → K) + insertZero i v := by
    funext k
    cases k using Fin.succAboveCases i with
    | x => simp
    | p j => simp [v]
  have hu : X u = u i • column X i + removeColumn X i v := by
    conv_lhs => rw [he]
    rw [map_add,map_smul]
    rfl
  rw [hu,hi]
  exact mem_sup.mpr ⟨_,smul_mem _ _ (subset_span (Set.mem_singleton _)),_,
    LinearMap.mem_range_self _ v,rfl⟩

namespace Triple

variable {X Y Z : (Fin (m+1) → K) →ₗ[K] L} {f : L →ₗ[K] K}
  (h : Triple X Y Z f) (i : Fin (m+1))

include h

theorem after_removal (hx : column X i = 1) (hy : column Y i = 1) (hz : column Z i = 1) :
    LocalData (removeColumn X i) (removeColumn Y i) (removeColumn Z i) f := by
  have h₁ (u) : f (X u * column Y i * column Z i) = u i := by
    rw [show column Y i = Y (Pi.single i 1) from rfl,h.on_column]
    simp
  have h₂ (u) : f (column X i * Y u * column Z i) = u i := by
    rw [show column X i = X (Pi.single i 1) from rfl,h.on_column]
    simp
  have h₃ (u) : f (column Y i * Z u * column X i) = u i := by
    rw [show column Y i = Y (Pi.single i 1) from rfl,h.cycle.on_column]
    simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have he := h₁ (Pi.single i 1)
    change f (column X i * column Y i * column Z i) = _ at he
    simpa [hx,hy,hz] using he
  · intro u
    simpa [removeColumn,hy,hz] using h₁ (insertZero i u)
  · intro u
    simpa [removeColumn,hx,hz] using h₂ (insertZero i u)
  · intro u
    simpa [removeColumn,hy,hx] using h₃ (insertZero i u)
  · intro u v
    simpa [removeColumn,hz] using h.on_column (insertZero i u) (insertZero i v) i
  · intro u v
    simpa [removeColumn,hy,mul_comm] using h.cycle.cycle.on_column
      (insertZero i v) (insertZero i u) i
  · intro u v
    simpa [removeColumn,hx] using h.cycle.on_column (insertZero i u) (insertZero i v) i
  · intro u v w
    simp only [removeColumn,LinearMap.comp_apply,h.tri]
    rw [Fin.sum_univ_succAbove _ i]
    simp

theorem width_deleted [FiniteDimensional K L] (hx : column X i = 1)
    (hy : column Y i = 1) (hz : column Z i = 1) :
    width X Y + finrank K ↥(LinearMap.range (removeColumn X i) ⊓
      LinearMap.range (removeColumn Y i)) ≤ 2*m+1 := by
  have ht := h.after_removal i hx hy hz
  let U := LinearMap.range (removeColumn X i)
  let V := LinearMap.range (removeColumn Y i)
  let W := span K {(1:L)}
  have hu : LinearMap.range X ≤ W ⊔ (U ⊔ V) :=
    (range_le X i hx).trans (sup_le_sup_left le_sup_left _)
  have hv : LinearMap.range Y ≤ W ⊔ (U ⊔ V) :=
    (range_le Y i hy).trans (sup_le_sup_left le_sup_right _)
  have hh := finrank_mono (sup_le hu hv)
  have ha := finrank_sup_add_finrank_inf_eq W (U ⊔ V)
  have hb := finrank_sup_add_finrank_inf_eq U V
  have hr : finrank K W = 1 := finrank_span_singleton one_ne_zero
  have hU : finrank K U = m := ht.rank
  have hV : finrank K V = m := ht.swap12.rank
  change width X Y + finrank K ↥(U ⊓ V) ≤ _
  unfold width
  omega

#print axioms after_removal
#print axioms width_deleted

end Triple

#print axioms insertZero_same
#print axioms insertZero_other
#print axioms range_le

end BinaryAnchor
