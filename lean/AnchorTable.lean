import AnchorBound

/-!
# Binary subranks through degree sixteen

The same list gives both exact subranks. Requiring seven products
forces degree sixteen and the explicit seven-column example attains it.
-/

namespace BinarySubrank

open Module

variable {n d : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L] [CharP L 2]

theorem fifteen (hd : finrank (ZMod 2) L = 15) :
    subrank L = 6 ∧ commonSubrank L = 6 := by
  refine ⟨?_,common_fifteen hd⟩
  have hl := (subrank_fifteen hd).1.trans (subrank_fifteen hd).2.1
  have ho : Ordinary L (subrank L) := subrank_greatest.1
  by_contra he
  have := ho.minimum (by omega)
  omega

theorem through_sixteen (hd : finrank (ZMod 2) L = d) (hu : d ≤ 16) :
    subrank L = degreeLower d ∧ commonSubrank L = degreeLower d := by
  by_cases h : d = 15
  · rw [h]
    exact fifteen (hd.trans h)
  rw [degreeLower,if_neg h]
  exact subrank_exact hd hu h

theorem through_sixteen_iff (hd : finrank (ZMod 2) L = d) (hu : d ≤ 16) (n : ℕ) :
    (Ordinary L n ↔ n ≤ degreeLower d) ∧ (Common L n ↔ n ≤ degreeLower d) := by
  refine ⟨⟨fun h => ?_, fun h => (common_table hd hu h).ordinary⟩,common_table_iff hd hu n⟩
  rw [← (through_sixteen hd hu).1]
  exact subrank_greatest.2 h

theorem minimum_seven_exact :
    IsLeast (ordinaryDegrees 7) 16 ∧ IsLeast (commonDegrees 7) 16 := by
  have hc := minimum_common_seven
  refine ⟨⟨⟨hc.1.1,hc.1.2.ordinary⟩,?_⟩,hc⟩
  intro d h
  have h' := h.2.minimum (by decide)
  rwa [GaloisField.finrank 2 h.1.ne'] at h'

theorem ordinary_degrees_bound (hn : 7 ≤ n) (hd : d ∈ ordinaryDegrees n) :
    2*n+2 ≤ d := by
  have h := hd.2.minimum hn
  rwa [GaloisField.finrank 2 hd.1.ne'] at h

theorem common_degrees_bound (hn : 7 ≤ n) (hd : d ∈ commonDegrees n) :
    2*n+2 ≤ d := ordinary_degrees_bound hn ⟨hd.1,hd.2.ordinary⟩

#print axioms fifteen
#print axioms through_sixteen
#print axioms through_sixteen_iff
#print axioms minimum_seven_exact
#print axioms ordinary_degrees_bound
#print axioms common_degrees_bound

end BinarySubrank
