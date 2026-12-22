import AnchorSupportBound
import AnchorSupport

/-!
# A lower bound for the weight of every nonzero common codeword

The common code has codimension at most c. The pair dimensions sharpen
the lower bound for its minimum distance, even if neither pair attains
the smallest dimension permitted by orthogonality.
-/

namespace BinaryAnchor.LocalData

open Module Submodule

local notation "K" => ZMod 2
variable {m : ℕ} {L : Type} [Field L] [Algebra K L]
variable {X Y Z : (Fin m → K) →ₗ[K] L} {f : L →ₗ[K] K}
variable [FiniteDimensional K L] (h : LocalData X Y Z f)
include h

theorem hamming_bound {c : ℕ} (hd : finrank K L = 2*m+1+c) :
    ∃ S : Submodule K (Fin m → K), m ≤ finrank K S + c ∧
      ∀ w ∈ S, w ≠ 0 →
        let s := (Finset.univ.filter fun i => w i ≠ 0).card
        m + 1 + 2 * (m - finrank K ↥(LinearMap.range Y ⊓ LinearMap.range Z))
          + (m - finrank K ↥(LinearMap.range X ⊓ LinearMap.range Y)) ≤ 3 * s + 3 * c := by
  obtain ⟨S, hdim, hS⟩ := h.common_code hd
  refine ⟨S, hdim, ?_⟩
  intro w hw hw0
  obtain ⟨e, he, hx, hy, hz, hs⟩ := hS w hw hw0
  let t := Finset.univ.filter fun i => w i ≠ 0
  have ht (i : Fin m) (hi : i ∉ t) : w i = 0 := by simpa [t] using hi
  have hb := h.support_bound (s := t) hd he hx hy hz
    (fun i hi => (hs i (ht i hi)).1) (fun i hi => (hs i (ht i hi)).2.1)
    (fun i hi => (hs i (ht i hi)).2.2)
  have hyz := h.pair_general hd
  have hxy := h.cycle.cycle.pair_general hd
  change _ ≤ 3 * t.card + 3 * c
  omega

#print axioms hamming_bound

end BinaryAnchor.LocalData
