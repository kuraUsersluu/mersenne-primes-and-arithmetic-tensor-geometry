import AnchorEstimate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# A binary code with a prescribed minimum distance

Two coordinates with different ratios supply a normalization at which
every nonzero word in the code of the triple intersection has weight
at least (m + 1)/2 - c. A large intersection of a coset with any
constant-weight layer preserves the distance between distinct words.
-/

namespace BinaryAnchor

open Module Finset
local notation "K" => ZMod 2

variable {m c : ℕ}

namespace Triple

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {X Y Z : (Fin (m+1) → K) →ₗ[K] L} {f : L →ₗ[K] K}
  (h : Triple X Y Z f) (hd : finrank K L = 2*m+1+c)

include h hd

private theorem distance_at (a : Fin (m+1))
    (ha : m+1 ≤ 2*(2*excess Y Z a + excess X Y a)) :
    ∃ S : Submodule K (Fin m → K), m ≤ finrank K S + c ∧
      ∀ v ∈ S, v ≠ 0 → m+1 ≤ 2*(univ.filter fun i => v i ≠ 0).card+2*c := by
  have h' := h.rescale (inv_ne_zero (h.nonzero a))
    (inv_ne_zero (h.swap.nonzero a)) (inv_ne_zero (h.cycle.cycle.nonzero a))
  have hl := h'.after_removal a (inv_mul_cancel₀ (h.nonzero a))
    (inv_mul_cancel₀ (h.swap.nonzero a)) (inv_mul_cancel₀ (h.cycle.cycle.nonzero a))
  obtain ⟨S,hS,hs⟩ := hl.hamming_bound hd
  refine ⟨S,hS,?_⟩
  intro v hv hv0
  have he := hs v hv hv0
  dsimp only at he
  have h₁ := h.cycle.deletion_excess a
  have h₂ := h.deletion_excess a
  omega

theorem distance_code {i j : Fin (m+1)} (he : ratio X Y i ≠ ratio X Y j) :
    ∃ S : Submodule K (Fin m → K), m ≤ finrank K S + c ∧
      ∀ v ∈ S, v ≠ 0 → m+1 ≤ 2*(univ.filter fun a => v a ≠ 0).card+2*c := by
  have h₁ := h.sum_excess he
  rcases h.two_changes he with h₂ | h₂
  · have h₃ := h.cycle.sum_excess h₂
    by_cases hi : m+1 ≤ 2*(2*excess Y Z i + excess X Y i)
    · exact h.distance_at hd i hi
    exact h.distance_at hd j (by omega)
  have h₃ := h.cycle.cycle.sum_excess h₂
  by_cases hi : m+1 ≤ 2*(2*excess X Y i + excess Z X i)
  · exact h.cycle.cycle.distance_at hd i hi
  exact h.cycle.cycle.distance_at hd j (by omega)

#print axioms distance_code

end Triple

theorem constant_weight_family (S : Submodule K (Fin m → K)) (hd : m ≤ finrank K S + c)
    (hs : ∀ v ∈ S, v ≠ 0 → m+1 ≤ 2*(univ.filter fun i => v i ≠ 0).card+2*c)
    (k : ℕ) (hk : k ≤ m) :
    ∃ A : Finset (Finset (Fin m)), 0 < A.card ∧ Nat.choose m k ≤ 2^c*A.card ∧
      (∀ p ∈ A, p.card = k) ∧
      ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        m+1 ≤ 2*((p \ q).card + (q \ p).card)+2*c := by
  classical
  letI := Fintype.ofFinite ((Fin m → K) ⧸ S)
  have hcard : Fintype.card ((Fin m → K) ⧸ S) ≤ 2^c := by
    rw [Module.card_eq_pow_finrank («K» := K), ZMod.card]
    have hr := S.finrank_quotient_add_finrank
    rw [finrank_pi, Fintype.card_fin] at hr
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let P := (univ : Finset (Fin m)).powersetCard k
  let word : Finset (Fin m) → Fin m → K := fun p i => if i ∈ p then 1 else 0
  let F := fun p => S.mkQ (word p)
  let A := fun y => P.filter fun p => F p = y
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun y => (A y).card) univ_nonempty
  have hsize : Nat.choose m k ≤ 2^c*(A y).card := by
    calc
      Nat.choose m k = P.card := by rw [show P = univ.powersetCard k from rfl,
        card_powersetCard, card_univ, Fintype.card_fin]
      _ = ∑ z, (A z).card :=
        card_eq_sum_card_fiberwise (f := F) (t := univ) (fun _ _ => mem_univ _)
      _ ≤ ∑ _z : (Fin m → K) ⧸ S, (A y).card := sum_le_sum hy
      _ = Fintype.card ((Fin m → K) ⧸ S) * (A y).card := by
        rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ 2^c*(A y).card := Nat.mul_le_mul_right _ hcard
  have hpos : 0 < (A y).card := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hsize
    exact (Nat.choose_pos hk).not_ge hsize
  refine ⟨A y,hpos,hsize,fun p hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2,?_⟩
  intro p hp q hq hpq
  have he : F p = F q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have hw : word p ≠ word q := by
    intro heq
    apply hpq
    ext i
    have hi := congrFun heq i
    by_cases hip : i ∈ p <;> by_cases hiq : i ∈ q <;> simp [word,hip,hiq] at hi ⊢
  have hdist := hs _ ((Submodule.Quotient.eq S).mp he) (sub_ne_zero.mpr hw)
  have hdiff : (univ.filter fun i => (word p - word q) i ≠ 0) = (p \ q) ∪ (q \ p) := by
    ext i
    by_cases hip : i ∈ p <;> by_cases hiq : i ∈ q <;> simp [word,hip,hiq]
  rw [hdiff] at hdist
  have := card_union_le (p \ q) (q \ p)
  omega

#print axioms constant_weight_family

end BinaryAnchor
