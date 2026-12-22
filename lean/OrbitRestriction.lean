import OrbitRows
import TraceProduct

/-!
# Restrictions of the coefficient at a single frequency

The columns form an arbitrary finite Galois set. Each row in each of
the three maps must be equivariant. The coefficient has a nonzero
weight at every column, with the weights also equivariant. All the rows
are chosen at once. The trace criterion applies to arbitrary tensors.
-/

namespace OrbitTrace

open MulAction TraceSubrank

variable {H X : Type} [Group H] [MulAction H X]
  {K E : Type} [Field K] [Field E] [Algebra K E]
  {I J P : Type}
  (σ : H ≃* (E ≃ₐ[K] E))

local notation "Ω" => orbitRel.Quotient H X

def Restricts [Fintype X] (w : X → E) (Z : I → J → P → K) : Prop :=
  ∃ (x : I → X → E) (y : J → X → E) (z : P → X → E),
    (∀ i, Equivariant σ (x i)) ∧ (∀ j, Equivariant σ (y j)) ∧
    (∀ k, Equivariant σ (z k)) ∧
    ∀ i j k, (∑ a, w a * x i a * y j a * z k a) = algebraMap K E (Z i j k)

variable [Fintype X] [Fintype (orbitRel.Quotient H X)] [CharZero K] [FiniteDimensional K E] [IsGalois K E]
  {w : X → E}

abbrev Fields (o : Ω) := ↥(Component σ o.out)

theorem trace_iff (hw : Equivariant σ w) (hn : ∀ a, w a ≠ 0)
    (Z : I → J → P → K) :
    Restricts σ w Z ↔
      ∃ (x : I → ∀ o : Ω, Fields σ o) (y : J → ∀ o : Ω, Fields σ o)
        (z : P → ∀ o : Ω, Fields σ o),
      ∀ i j k, traceSum K (Fields σ) Finset.univ (x i) (y j) (z k) = Z i j k := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    refine ⟨fun i o => value σ (hw.mul (hx i)) o.out, fun j o => value σ (hy j) o.out,
      fun k o => value σ (hz k) o.out, fun i j k => ?_⟩
    apply (algebraMap K E).injective
    exact (rows_sum σ (((hw.mul (hx i)).mul (hy j)).mul (hz k))).symm.trans (h i j k)
  · rintro ⟨x,y,z,h⟩
    choose u hu hu' using fun i => extend σ (x i)
    choose v hv hv' using fun j => extend σ (y j)
    choose t ht ht' using fun k => extend σ (z k)
    refine ⟨fun i a => u i a / w a, v, t, ?_, hv, ht, ?_⟩
    · intro i g a
      dsimp only
      rw [hu, hw, map_div₀]
    intro i j k
    calc
      _ = ∑ a, u i a * v j a * t k a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_div_cancel₀ _ (hn a)]
      _ = _ := by
        rw [rows_sum σ (((hu i).mul (hv j)).mul (ht k)), ← h i j k]
        congr 1
        refine Finset.sum_congr rfl fun o _ => ?_
        apply congrArg (Algebra.trace K (Fields σ o))
        apply Subtype.ext
        change u i o.out * v j o.out * t k o.out = _
        rw [hu',hv',ht']
        rfl

/-- The maximal diagonal size, expressed using actual orbit cardinalities. -/
theorem diagonal (hw : Equivariant σ w) (hn : ∀ a, w a ≠ 0) (t : ℕ) :
    Restricts σ w (fun i j k : Fin t => if i = j ∧ j = k then 1 else 0) ↔
      t ≤ ∑ o : Ω, (Nat.card (orbit H o.out) + 1) / 2 := by
  rw [trace_iff σ hw hn]
  have he := TraceSubrank.subrank K (Fields σ (X := X)) Finset.univ t
  refine he.trans ?_
  simp only [Fields, degree σ]

#print axioms trace_iff
#print axioms diagonal

end OrbitTrace
