import AnchorSphereAux
import AnchorShorten
import AnchorRate
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Transferring a binary code rate bound to field multiplication

The input bound for binary linear codes is a hypothesis throughout.
All finite comparisons of lengths, dimensions and distances use integers.
-/

namespace BinarySubrank

open Module BinaryAnchor Filter Topology
local notation "K" => ZMod 2

/-- The external bound required only at relative distance 0.1270562. -/
def CodeRate (B : ℕ) : Prop :=
  ∀ m : ℕ, B ≤ m → ∀ S : Submodule K (Fin m → K),
    (∀ v ∈ S, v ≠ 0 → 1270562*m ≤ 10000000*(Finset.univ.filter fun i => v i ≠ 0).card) →
    10000000*finrank K S < 6270562*m

variable (B : ℕ) (hB : CodeRate B)
include hB

theorem Ordinary.transfer_excess {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {n c : ℕ} (h : Ordinary L n) (hn : 3 ≤ n) (hd : finrank K L + 1 = 2*n+c) :
    n-2 < B ∨ 3729438*(n-2) < 10000000*(c+2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [Nat.add_sub_cancel]
  by_cases hm : m < B
  · exact Or.inl hm
  right
  obtain ⟨X,Y,D,hD⟩ := h
  obtain ⟨_,_,ht⟩ := of_maps (by omega) X Y D hD
  obtain ⟨_,_,_,_,hs,i,j,he⟩ := ht.shorten (by omega)
  have hd' : finrank K L = 2*m+1+(c+2) := by omega
  obtain ⟨S,hS,hw⟩ := hs.distance_code hd' he
  by_contra! hsmall
  have hdim := hB m (le_of_not_gt hm) S (by
    intro v hv hv0
    have := hw v hv hv0
    omega)
  omega

theorem transfer_bound (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [FiniteDimensional K L] :
    23729438 * subrank L ≤ 10000000 * finrank K L + 23729438 * (B+2) := by
  have h : Ordinary L (subrank L) := subrank_greatest.1
  have hb := h.degree_bound
  unfold degreeNeeded at hb
  have hd : finrank K L + 1 = 2*subrank L + (finrank K L + 1 - 2*subrank L) := by
    split_ifs at hb <;> omega
  by_cases hn : 3 ≤ subrank L
  · rcases Ordinary.transfer_excess B hB h hn hd with hsmall|hlarge <;> omega
  omega

theorem transfer_limsup :
    limsup (fun d : ℕ => (subrank (GaloisField 2 d) : ℝ)/(d:ℝ)) atTop ≤ 10000000/23729438 := by
  let u (d : ℕ) := 10000000/23729438 + ((B:ℝ)+2)/(d:ℝ)
  have ht : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun d : ℕ => ((B:ℝ)+2)/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hu : Tendsto u atTop (𝓝 (10000000/23729438)) := by
    simpa [u] using hc.const_add (10000000/23729438)
  have hle : (fun d : ℕ => (subrank (GaloisField 2 d) : ℝ)/(d:ℝ)) ≤ᶠ[atTop] u := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hb := transfer_bound B hB (GaloisField 2 d)
    rw [GaloisField.finrank 2 (by omega : d ≠ 0)] at hb
    have hb' : 23729438 * (subrank (GaloisField 2 d) : ℝ) ≤
        10000000 * (d:ℝ) + 23729438 * ((B:ℝ)+2) := by exact_mod_cast hb
    dsimp [u]
    field_simp
    linarith only [hb']
  have hr : IsCoboundedUnder (· ≤ ·) atTop (fun d : ℕ => (subrank (GaloisField 2 d) : ℝ)/(d:ℝ)) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun d => by positivity
  exact (limsup_le_limsup hle hr hu.isBoundedUnder_le).trans_eq hu.limsup_eq

#print axioms Ordinary.transfer_excess
#print axioms transfer_bound
#print axioms transfer_limsup

end BinarySubrank
