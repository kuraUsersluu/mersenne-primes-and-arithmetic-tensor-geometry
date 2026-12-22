import HullGrowth
import HullCommon
import HullPlane
import BinaryTable

/-!
# Common binary inputs for at least seven coordinates

The degree of the extension is at least 2n+2. For seven coordinates
the bound is attained, and the common subrank in degree fifteen is six.
-/

namespace BinaryHull

open Module

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

include h

theorem impossible (hn : 7 ≤ n) (hd : finrank K L = 2*n+1) : False := by
  obtain ⟨M,hm⟩ := common_form X D h hn hd
  exact common_form_impossible X D h hn hd M hm

theorem minimum (hn : 7 ≤ n) : 2*n+2 ≤ finrank K L := by
  have := degree_bound X D h hn
  by_contra! he
  exact impossible X D h hn (by omega)

#print axioms impossible
#print axioms minimum

end BinaryHull

namespace BinarySubrank

open Module

variable {n d : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L]

theorem Common.minimum (h : Common L n) (hn : 7 ≤ n) :
    2*n+2 ≤ finrank (ZMod 2) L := by
  obtain ⟨X,D,h⟩ := h
  exact BinaryHull.minimum X D h hn

theorem minimum_common_seven : IsLeast (commonDegrees 7) 16 := by
  refine ⟨⟨by decide,common_table (GaloisField.finrank 2 (by decide : 16 ≠ 0))
    (by decide) (by decide)⟩,?_⟩
  intro d h
  have hu := h.2.minimum (by decide)
  rwa [GaloisField.finrank 2 h.1.ne'] at hu

variable [CharP L 2]

theorem common_fifteen (hd : finrank (ZMod 2) L = 15) :
    commonSubrank L = 6 := by
  have hl := (subrank_fifteen hd).1
  by_contra h
  have hc : Common L (commonSubrank L) := commonSubrank_greatest.1
  have := hc.minimum (by omega)
  omega

theorem common_exact (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16) :
    commonSubrank L = degreeLower d := by
  by_cases h : d = 15
  · rw [h]
    exact common_fifteen (hd.trans h)
  rw [degreeLower,if_neg h]
  exact (subrank_exact hd h16 h).2

theorem common_table_iff (hd : finrank (ZMod 2) L = d) (h16 : d ≤ 16) (n : ℕ) :
    Common L n ↔ n ≤ degreeLower d := by
  refine ⟨fun h => ?_,common_table hd h16⟩
  rw [← common_exact hd h16]
  exact commonSubrank_greatest.2 h

#print axioms Common.minimum
#print axioms minimum_common_seven
#print axioms common_fifteen
#print axioms common_exact
#print axioms common_table_iff

end BinarySubrank
