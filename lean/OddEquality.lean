import OddDirections
import OddInterpolation

/-!
# Exact criterion in odd degree

At equality in a commutative algebra with unit input vectors, every
field quotient has a single generator. In particular the diagonal
of size n+1 is attainable for multiplication in a field
of degree 2n+1 if and only if the extension is simple and the ground
field contains n distinct elements. Separability is not assumed.
-/

namespace OddMultiplication

open IntermediateField Module Finset

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

namespace Normalized

section Projection

variable {R : Type} [CommRing R] [Algebra K R] [FiniteDimensional K R]

theorem generates_projection (A : Normalized K R n) (hd : finrank K R = 2*n+1)
    (f : R →ₐ[K] L) (hf : Function.Surjective f)
    (B : IntermediateField K L) (hx : ∀ i : Fin n, f (A.x i) ∈ B) : B = ⊤ := by
  have hsum (v : Fin n → K) : f (∑ i, v i • A.x i) ∈ B := by
    rw [map_sum]
    exact B.sum_mem fun i _ => by rw [map_smul]; exact B.smul_mem (hx i)
  have hx' (i : Option (Fin n)) : f (A.x i) ∈ B := by
    cases i with
    | none => rw [A.x₀,map_one]; exact B.one_mem
    | some i => exact hx i
  have hy (i : Option (Fin n)) : f (A.y i) ∈ B := by
    cases i with
    | none => rw [A.y₀,map_one]; exact B.one_mem
    | some i =>
      rw [A.kernel hd (A.y i) (A.swap.x_zero i)]
      exact hsum _
  apply top_unique
  intro t _
  obtain ⟨z,rfl⟩ := hf t
  obtain ⟨u,v,he,_⟩ := A.expansion hd z
  rw [he,map_add]
  refine B.add_mem ?_ (hsum v)
  rw [map_sum]
  exact B.sum_mem fun i _ => by
    rw [map_smul,map_mul]
    exact B.smul_mem (B.mul_mem (hx' i) (hy i))

/-- Projecting to a field preserves generation. The distinct elements of K
were obtained in R, before applying the quotient map. -/
theorem necessary_projection (A : Normalized K R n) (hd : finrank K R = 2*n+1)
    (hx : ∀ i : Fin n, IsUnit (A.x i)) (f : R →ₐ[K] L) (hf : Function.Surjective f) :
    (∃ θ : L, adjoin K ({θ} : Set L) = ⊤) ∧ Nonempty (Fin n ↪ K) := by
  rcases isEmpty_or_nonempty (Fin n) with h|h
  · exact ⟨⟨0,A.generates_projection hd f hf _ (fun i => isEmptyElim i)⟩,
      ⟨⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩⟩⟩
  let j : Fin n := Classical.choice h
  obtain ⟨θ,hθ⟩ := (hx j).exists_right_inv
  obtain ⟨ξ,c,hc,he⟩ := A.directions_units hd hx j hθ
  let B := adjoin K ({f θ} : Set L)
  refine ⟨⟨f θ,A.generates_projection hd f hf B ?_⟩, ⟨ξ⟩⟩
  intro i
  have hp := congrArg f (he i)
  rw [map_mul,map_sub,f.commutes,f.commutes] at hp
  have hn : f θ - algebraMap K L (ξ i) ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hp
    exact hc i ((algebraMap K L).injective (hp.symm.trans (map_zero _).symm))
  rw [(eq_div_iff hn).mpr hp]
  exact B.div_mem (B.algebraMap_mem _) (B.sub_mem (mem_adjoin_simple_self K (f θ))
    (B.algebraMap_mem _))

end Projection

variable [FiniteDimensional K L]

theorem generates (A : Normalized K L n) (hd : finrank K L = 2*n+1)
    (B : IntermediateField K L) (hx : ∀ i : Fin n, A.x i ∈ B) : B = ⊤ :=
  A.generates_projection hd (AlgHom.id K L) (fun z => ⟨z,rfl⟩) B hx

theorem necessary (A : Normalized K L n) (hd : finrank K L = 2*n+1) :
    (∃ θ : L, adjoin K ({θ} : Set L) = ⊤) ∧ Nonempty (Fin n ↪ K) :=
  A.necessary_projection hd (fun i => isUnit_iff_ne_zero.mpr (A.x_ne i))
    (AlgHom.id K L) (fun z => ⟨z,rfl⟩)

end Normalized

variable [FiniteDimensional K L]

theorem equality (hd : finrank K L = 2*n+1) :
    Attains K L n ↔
      (∃ θ : L, adjoin K ({θ} : Set L) = ⊤) ∧ Nonempty (Fin n ↪ K) := by
  constructor
  · intro h
    exact (normalize h).some.necessary hd
  · rintro ⟨hs,⟨ξ⟩⟩
    obtain ⟨B⟩ := power_basis hs
    obtain ⟨x,D,h⟩ := lower B (by omega : 2 * n < finrank K L) ξ
    exact ⟨x,x,D,h⟩

#print axioms Normalized.generates_projection
#print axioms Normalized.necessary_projection
#print axioms Normalized.generates
#print axioms equality

end OddMultiplication
