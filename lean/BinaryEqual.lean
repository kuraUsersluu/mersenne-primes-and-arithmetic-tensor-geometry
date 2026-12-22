import BinaryEqualCoeffs
import BinaryEqualOrth

/-!
# Two coincident lists in the binary even-degree problem

Join distinct indices when their product lies outside the span of y.
There are no isolated vertices. If two vertices are nonadjacent, all
their neighbors coincide, forcing a star. In the complete graph use
all vertices, and in the star use its leaves. Both sets yield a common
remainder on at least four indices.
-/

namespace BinarySubrank.Lists

open Finset Module

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L]
  [Algebra (ZMod 2) L] [CharP L 2] [FiniteDimensional (ZMod 2) L]
  {x y : J → L} {φ : L →ₗ[ZMod 2] ZMod 2} (h : Lists φ x y y)

include h

/-- A nonedge forces every edge to pass through a single vertex. -/
theorem star_of_nonedge (hn : 3 ≤ Fintype.card J)
    (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
    {a b : J} (hab : y a * y b ∈ space (ZMod 2) y) :
    ∃ s : J, (∀ i, i ≠ s → y i * y s ∉ space (ZMod 2) y) ∧
      ∀ i j, i ≠ s → j ≠ s → i ≠ j → y i * y j ∈ space (ZMod 2) y := by
  obtain ⟨s,has,hs⟩ := h.no_isolated hn a
  obtain ⟨t,hbt,ht⟩ := h.no_isolated hn b
  have hst := h.same_neighbor hd hab has hs hbt ht
  subst t
  have ha (i : J) (hai : a ≠ i) (hi : y a * y i ∉ space (ZMod 2) y) : i = s :=
    h.same_neighbor hd hab hai hi hbt ht
  have he (i j : J) (his : i ≠ s) (hij : i ≠ j)
      (hp : y i * y j ∉ space (ZMod 2) y) : j = s := by
    by_cases hia : i = a
    · subst i
      exact ha j hij hp
    have hai : y a * y i ∈ space (ZMod 2) y :=
      Classical.byContradiction fun h0 => his (ha i (Ne.symm hia) h0)
    exact (h.same_neighbor hd hai has hs hij hp).symm
  refine ⟨s,?_,?_⟩
  · intro i his
    obtain ⟨j,hij,hp⟩ := h.no_isolated hn i
    rwa [he i j his hij hp] at hp
  · intro i j his hjs hij
    exact Classical.byContradiction fun hp => hjs (he i j his hij hp)

/-- In dimension 2m + 2 over the binary field a normalized diagonal with
m + 1 entries cannot have two coincident lists when m ≥ 5. -/
theorem equal_lists (hn : 5 ≤ Fintype.card J)
    (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2) : False := by
  by_cases hp : ∃ i j, i ≠ j ∧ y i * y j ∈ space (ZMod 2) y
  · obtain ⟨i,j,_,hij⟩ := hp
    obtain ⟨s,hs,hl⟩ := h.star_of_nonedge (by omega) hd hij
    have hc : 4 ≤ (univ.erase s).card := by
      rw [card_erase_of_mem (mem_univ s),card_univ]
      omega
    apply h.no_common_class (univ.erase s) hc 0
    · intro i hi j hj hij
      rw [sub_zero]
      exact hl i j (mem_erase.mp hi).1 (mem_erase.mp hj).1 hij
    · intro i hi a ha k hki hka
      have his := (mem_erase.mp hi).1
      have has := (mem_erase.mp ha).1
      by_cases hks : k = s
      · subst k
        exact h.pair_difference hd his has (hs i his) (hs a has)
      · exact (space (ZMod 2) y).sub_mem (hl i k his hks hki.symm)
          (hl a k has hks hka.symm)
  · have hall (i j : J) (hij : i ≠ j) : y i * y j ∉ space (ZMod 2) y :=
      fun he => hp ⟨i,j,hij,he⟩
    obtain ⟨a⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨b,hab,hb⟩ := h.no_isolated (by omega) a
    apply h.no_common_class univ (by rw [card_univ]; omega) (y a * y b)
    · intro i _ j _ hij
      exact h.pair_difference hd hij hab (hall i j hij) hb
    · intro i _ j _ k hki hkj
      exact h.pair_difference hd hki.symm hkj.symm (hall i k hki.symm) (hall j k hkj.symm)

#print axioms star_of_nonedge
#print axioms equal_lists

section Spans

variable {z : J → L}

omit h [CharP L 2] [FiniteDimensional (ZMod 2) L] in
/-- Over the binary field a coincident pair of spans gives exactly
coincident columns at each index. -/
theorem lists_eq_of_spans (g : Lists φ x y z)
    (he : space (ZMod 2) y = space (ZMod 2) z) : y = z := by
  have hm (i : J) : y i ∈ space (ZMod 2) z := he ▸ in_space _ y i
  funext i
  have hy := g.cycle.swap12.expand (hm i)
  rw [sum_eq_single_of_mem i (mem_univ i)] at hy
  · rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (φ (y i * y i * x i)) with h0 | h1
    · rw [h0,zero_smul] at hy
      exact (entry_ne_zero g.swap12.independent i hy).elim
    · rwa [h1,one_smul] at hy
  · intro j _ hji
    rw [mul_comm (y i), g.cycle.swap12.entry (hm j) hji.symm, zero_smul]

omit h in
theorem equal_spans (g : Lists φ x y z) (hn : 5 ≤ Fintype.card J)
    (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)
    (he : space (ZMod 2) y = space (ZMod 2) z) : False := by
  rw [← g.lists_eq_of_spans he] at g
  exact g.equal_lists hn hd

#print axioms lists_eq_of_spans
#print axioms equal_spans

end Spans

end BinarySubrank.Lists
