import MixedUnits
import MultCombine
import MultProduct

/-!
# Separation of the odd factors

The fields of odd degree must each attain their own bound. All fields
of even degree together must attain theirs. An equality in a projected
rank allows induction. On a product admitting no split, the unit
argument applies as soon as one field has odd degree.
-/

namespace MultProduct

open Finset Module TraceSubrank

variable {K : Type} [Field K] {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] {A : Finset ι} {o : ι}

theorem Attained.of_singletons (hs : ∀ i ∈ A, Attained K L {i}) : Attained K L A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact attained_empty K L
  | @insert i A hi ih =>
    have ha := ih (fun j hj => hs j (mem_insert_of_mem hj))
    have hd : Disjoint {i} A := disjoint_singleton_left.mpr hi
    simpa using (hs i (mem_insert_self i A)).union ha hd

theorem attained_iff_entries {n : ℕ} (hn : (finrank K (L o) + 1) / 2 = n+1) :
    Attained K L {o} ↔ OddMultiplication.Attains K (L o) n := by
  rw [attained_singleton,hn]
  let e : Option (Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_option,Fintype.card_fin])
  constructor
  · rintro ⟨x,y,D,h⟩
    refine ⟨x ∘ e,y ∘ e,D ∘ e,fun i j k => ?_⟩
    simpa only [Function.comp_apply,e.injective.eq_iff] using h (e i) (e j) (e k)
  · rintro ⟨x,y,D,h⟩
    refine ⟨x ∘ e.symm,y ∘ e.symm,D ∘ e.symm,fun i j k => ?_⟩
    simpa only [Function.comp_apply,e.symm.injective.eq_iff] using h (e.symm i) (e.symm j) (e.symm k)

variable [∀ i, FiniteDimensional K (L i)]

theorem Block.singletons {J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {x y z : J → ∀ i, L i} {φ : ∀ i, L i →ₗ[K] K}
    (h : Block K L φ A x y z) (ho : o ∈ A) (hd : Odd (finrank K (L o))) :
    ∀ i ∈ A, Attained K L {i} := by
  intro i hi
  let n := (finrank K (L i) + 1) / 2 - 1
  have hp : 0 < finrank K (L i) := finrank_pos
  apply (attained_iff_entries (n := n) (by unfold n; omega)).mpr
  exact h.factor ho hd hi (by unfold n; omega)

theorem Attained.parts (h : Attained K L A) :
    Attained K L (A.filter fun i => ¬Odd (finrank K (L i))) ∧
    ∀ i ∈ A, Odd (finrank K (L i)) → Attained K L {i} := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : ∃ o ∈ A, Odd (finrank K (L o))
    · obtain ⟨o,ho,hd⟩ := he
      by_cases hs : ∃ S ⊂ A, S.Nonempty ∧ Attained K L S ∧ Attained K L (A \ S)
      · obtain ⟨S,hS,hne,hl,hr⟩ := hs
        obtain ⟨i,hi⟩ := hne
        have hp : A \ S ⊂ A :=
          ⟨sdiff_subset,fun m => (mem_sdiff.mp (m (hS.1 hi))).2 hi⟩
        obtain ⟨el,ol⟩ := ih S hS hl
        obtain ⟨er,orr⟩ := ih (A \ S) hp hr
        constructor
        · have hu := el.union er (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
            (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁))
          rwa [← filter_union,union_sdiff_of_subset hS.1] at hu
        · intro j hj hodd
          by_cases hmem : j ∈ S
          · exact ol j hmem hodd
          · exact orr j (mem_sdiff.mpr ⟨hj,hmem⟩) hodd
      · obtain ⟨φ,hφ⟩ := exists_nonzero K L
        have hiff (U : Finset ι) : Attained K L U ↔ Full K L φ U :=
          attained_iff_diagonal fun i _ => hφ i
        obtain ⟨x,y,z,hz⟩ := (hiff A).mp h
        have hb : Block K L φ A x y z := by
          refine ⟨hz,fun i _ => hφ i,Fintype.card_fin _,⟨o,ho⟩,?_⟩
          rintro S hS hne ⟨hl,hr⟩
          exact hs ⟨S,hS,hne,(hiff S).mpr hl,(hiff _).mpr hr⟩
        have ha := hb.singletons ho hd
        exact ⟨Attained.of_singletons (fun i hi => ha i (mem_filter.mp hi).1),
          fun i hi _ => ha i hi⟩
    · simp only [not_exists,not_and] at he
      rw [filter_true_of_mem he]
      exact ⟨h,fun i hi hd => (he i hi hd).elim⟩

theorem attained_iff_parts :
    Attained K L A ↔ Attained K L (A.filter fun i => ¬Odd (finrank K (L i))) ∧
      ∀ i ∈ A, Odd (finrank K (L i)) → Attained K L {i} := by
  classical
  refine ⟨Attained.parts,?_⟩
  rintro ⟨he,ho⟩
  have ha : Attained K L (A.filter fun i => Odd (finrank K (L i))) :=
    Attained.of_singletons fun i hi => ho i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hu := ha.union he (disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2 (mem_filter.mp hi).2)
  rwa [filter_union_filter_not_eq] at hu

#print axioms Attained.of_singletons
#print axioms attained_iff_entries
#print axioms Block.singletons
#print axioms Attained.parts
#print axioms attained_iff_parts

end MultProduct
