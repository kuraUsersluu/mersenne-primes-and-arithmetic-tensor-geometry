import AnchorSphereAux
import AnchorAverage
import AnchorShorten

/-!
# Counting words on a Hamming sphere

The size M counts all words of weight k in a single coset. The two
inequalities compare its size with the number of cosets and its pairwise
distances with the lower bound obtained from the three lists.
-/

namespace BinaryAnchor.Triple

open Module Finset
local notation "K" => ZMod 2
variable {m c : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {X Y Z : (Fin (m+1) → K) →ₗ[K] L} {f : L →ₗ[K] K}
  (h : Triple X Y Z f) (hd : finrank K L = 2*m+1+c)
  {i j : Fin (m+1)} (he : ratio X Y i ≠ ratio X Y j)

include h hd he

theorem sphere_bound (k : ℕ) (hk : k ≤ m) :
    ∃ M : ℕ, 0 < M ∧ Nat.choose m k ≤ 2^c*M ∧
      m*(m+1)*M ≤ 2*c*m*M + 4*k*(m-k)*M + m*(m+1) := by
  obtain ⟨S,hS,hs⟩ := h.distance_code hd he
  obtain ⟨A,hA,hsize,hw,hpair⟩ := constant_weight_family S hS hs k hk
  refine ⟨A.card,hA,hsize,?_⟩
  letI : Nonempty ↥A := Fintype.card_pos_iff.mp (by rwa [Fintype.card_coe])
  simpa only [Fintype.card_coe] using
    average_bound (c := c) (fun p : ↥A => p.val) (fun p => hw p p.property)
      (fun p q hpq => hpair p p.property q q.property (fun h' => hpq (Subtype.ext h')))

theorem sphere_count (k : ℕ) (hk : k ≤ m) (hm : 0 < m)
    (hgap : 2*c*m + 4*k*(m-k) + m ≤ m*(m+1)) :
    Nat.choose m k ≤ 2^c*(m+1) := by
  obtain ⟨M,_,hsize,havg⟩ := h.sphere_bound hd he k hk
  apply hsize.trans
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ hm
  have h' := (Nat.mul_le_mul_right M hgap).trans havg
  rw [add_mul, add_mul] at h'
  exact Nat.le_of_add_le_add_left h'

#print axioms sphere_bound
#print axioms sphere_count

end BinaryAnchor.Triple

namespace BinaryAnchor

open Module
local notation "K" => ZMod 2

/-- A bound for arbitrary input maps of size m + 2. Shortening one
column increases the excess by two, and normalization removes another. -/
theorem maps_sphere_count {m c : ℕ} {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] (X Y : (Fin (m+2) → K) →ₗ[K] L)
    (D : L →ₗ[K] (Fin (m+2) → K)) (h : ∀ u v, D (X u * Y v) = u*v)
    (hd : finrank K L + 1 = 2*(m+2) + c) (k : ℕ) (hk : k ≤ m) (hm : 0 < m)
    (hgap : 2*(c+2)*m + 4*k*(m-k) + m ≤ m*(m+1)) :
    Nat.choose m k ≤ 2^(c+2)*(m+1) := by
  obtain ⟨_,_,ht⟩ := of_maps (by omega) X Y D h
  obtain ⟨_,_,_,_,hs,i,j,he⟩ := ht.shorten (by omega)
  have hd' : finrank K L = 2*m+1+(c+2) := by omega
  exact hs.sphere_count hd' he k hk hm hgap

#print axioms maps_sphere_count

end BinaryAnchor
