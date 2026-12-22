import AnchorTable
import BinarySeventeen
import BinaryEighteen
import BinaryNineteen

/-!
# Binary multiplication in degrees seventeen, eighteen and nineteen

Seven products are possible in degree seventeen, and eight are possible
in degree nineteen. In degree eighteen the result here is a lower bound of
seven and an upper bound of eight under either input convention.
-/

namespace BinarySubrank

open Module

variable {n d : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L] [CharP L 2]

omit [CharP L 2] [FiniteDimensional (ZMod 2) L] in
private theorem table_more {k : ℕ} (hn : n ≤ k)
    (hc : ∃ (x : Fin k → L) (D : Fin k → L →ₗ[ZMod 2] ZMod 2),
      ∀ i j k, D k (x i * x j) = if i = j ∧ j = k then 1 else 0) : Common L n := by
  obtain ⟨x,D,h⟩ := hc
  let e : Fin n ↪ Fin k := Fin.castLEEmb hn
  apply maps_of_columns (x ∘ e) (D ∘ e)
  intro i j k
  simpa only [Function.comp_apply, e.injective.eq_iff] using h (e i) (e j) (e k)

theorem seventeen (hd : finrank (ZMod 2) L = 17) :
    subrank L = 7 ∧ commonSubrank L = 7 := by
  have hc : Common L 7 := table_more le_rfl (degree_seventeen_common hd)
  have ho : Ordinary L (subrank L) := subrank_greatest.1
  have h₁ : 7 ≤ commonSubrank L := commonSubrank_greatest.2 hc
  have h₂ : commonSubrank L ≤ subrank L :=
    subrank_greatest.2 (show Common L (commonSubrank L) from commonSubrank_greatest.1).ordinary
  have := ho.minimum (by omega)
  omega

theorem eighteen (hd : finrank (ZMod 2) L = 18) :
    7 ≤ commonSubrank L ∧ commonSubrank L ≤ subrank L ∧ subrank L ≤ 8 := by
  have hc : Common L 7 := table_more le_rfl (degree_eighteen_common hd)
  have ho : Ordinary L (subrank L) := subrank_greatest.1
  have h₁ : 7 ≤ commonSubrank L := commonSubrank_greatest.2 hc
  have h₂ : commonSubrank L ≤ subrank L :=
    subrank_greatest.2 (show Common L (commonSubrank L) from commonSubrank_greatest.1).ordinary
  have := ho.minimum (by omega)
  omega

theorem nineteen (hd : finrank (ZMod 2) L = 19) :
    subrank L = 8 ∧ commonSubrank L = 8 := by
  have hc : Common L 8 := table_more le_rfl (degree_nineteen_common hd)
  have ho : Ordinary L (subrank L) := subrank_greatest.1
  have h₁ : 8 ≤ commonSubrank L := commonSubrank_greatest.2 hc
  have h₂ : commonSubrank L ≤ subrank L :=
    subrank_greatest.2 (show Common L (commonSubrank L) from commonSubrank_greatest.1).ordinary
  have := ho.minimum (by omega)
  omega

theorem minimum_eight :
    IsLeast (ordinaryDegrees 8) (sInf (ordinaryDegrees 8)) ∧
    IsLeast (commonDegrees 8) (sInf (commonDegrees 8)) ∧
    18 ≤ sInf (ordinaryDegrees 8) ∧
    sInf (ordinaryDegrees 8) ≤ sInf (commonDegrees 8) ∧
    sInf (commonDegrees 8) ≤ 19 := by
  have hc : 19 ∈ commonDegrees 8 :=
    ⟨by decide,table_more le_rfl
       (degree_nineteen_common (GaloisField.finrank 2 (by decide : 19 ≠ 0)))⟩
  have hs : commonDegrees 8 ⊆ ordinaryDegrees 8 := fun _ h => ⟨h.1,h.2.ordinary⟩
  have ho' := Nat.sInf_mem (show (ordinaryDegrees 8).Nonempty from ⟨19,hs hc⟩)
  have hc' := Nat.sInf_mem (show (commonDegrees 8).Nonempty from ⟨19,hc⟩)
  exact ⟨⟨ho',fun _ h => Nat.sInf_le h⟩,⟨hc',fun _ h => Nat.sInf_le h⟩,
     ordinary_degrees_bound (by decide) ho',Nat.sInf_le (hs hc'),Nat.sInf_le hc⟩

#print axioms seventeen
#print axioms eighteen
#print axioms nineteen
#print axioms minimum_eight

end BinarySubrank
