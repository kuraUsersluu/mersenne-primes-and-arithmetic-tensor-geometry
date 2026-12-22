import OrbitTrace

/-!
# Equivariant rows and their values at representatives

Each orbit contributes one freely chosen value in the fixed field of
its stabilizer. The extension to the orbit is independent of the group
element carrying its representative to a prescribed point.
-/

namespace OrbitTrace

open MulAction

variable {H X : Type} [Group H] [MulAction H X]
  {K E : Type} [Field K] [Field E] [Algebra K E]

local notation "Ω" => orbitRel.Quotient H X

private theorem lift_row (σ : H ≃* (E ≃ₐ[K] E)) (a : X)
    (z : Component σ a) :
    ∃ y : X → E, ∀ g : H, y (g • a) = σ g (z : E) := by
  classical
  have he (g k : H) (h : g • a = k • a) : σ g (z : E) = σ k (z : E) := by
    have hh := (mem_component σ).mp z.property (k⁻¹ * g) (by
      rw [mul_smul, h, inv_smul_smul])
    apply (σ k).symm.injective
    rw [map_mul, map_inv, AlgEquiv.mul_apply] at hh
    rw [AlgEquiv.symm_apply_apply]
    exact hh
  let y (b : X) := if h : ∃ g : H, g • a = b then σ h.choose (z : E) else 0
  refine ⟨y, fun g => ?_⟩
  have h : ∃ k : H, k • a = g • a := ⟨g,rfl⟩
  simp only [y, dif_pos h]
  exact he _ _ h.choose_spec

variable (σ : H ≃* (E ≃ₐ[K] E))

private theorem prescribed (z : ∀ o : Ω, Component σ o.out) :
    ∃ x : X → E, ∀ (o : Ω) (g : H), x (g • o.out) = σ g (z o : E) := by
  choose y hy using fun o : Ω => lift_row σ o.out (z o)
  refine ⟨fun b => y (Quotient.mk'' b) b, fun o g => ?_⟩
  have ho : (Quotient.mk'' (g • o.out) : Ω) = o := by
    refine Eq.trans ?_ o.out_eq'
    rw [Quotient.eq'', orbitRel_apply]
    exact ⟨g,rfl⟩
  dsimp only
  rw [ho, hy]

theorem extend (z : ∀ o : Ω, Component σ o.out) :
    ∃ x : X → E, Equivariant σ x ∧ ∀ o : Ω, x o.out = (z o : E) := by
  obtain ⟨x,hx⟩ := prescribed σ z
  refine ⟨x, ?_,fun o => by simpa using hx o 1⟩
  intro k b
  let o : Ω := Quotient.mk'' b
  have hb : b ∈ orbit H o.out := by
    rw [← orbitRel_apply, ← Quotient.eq'', o.out_eq']
  obtain ⟨g,hg⟩ := hb
  rw [← hg, ← mul_smul, hx, hx, map_mul, AlgEquiv.mul_apply]

theorem Equivariant.mul {σ : H ≃* (E ≃ₐ[K] E)} {x y : X → E}
    (hx : Equivariant σ x) (hy : Equivariant σ y) :
    Equivariant σ (fun a => x a * y a) := by
  intro g b
  dsimp only
  rw [hx,hy,map_mul]

theorem rows_sum [Fintype X] [Fintype Ω] [CharZero K] [FiniteDimensional K E] [IsGalois K E]
    {x : X → E} (hx : Equivariant σ x) :
    (∑ a, x a) =
    algebraMap K E (∑ o : Ω, Algebra.trace K (Component σ o.out) (value σ hx o.out)) := by
  classical
  letI : ∀ o : Ω, Fintype (orbit H o.out) := fun _ => Fintype.ofFinite _
  calc
    _ = ∑ v : Σ o : Ω, orbit H o.out, x v.2 :=
      Fintype.sum_equiv (selfEquivSigmaOrbits H X) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_sigma, map_sum]
      exact Finset.sum_congr rfl fun o _ => (orbit_sum σ o.out hx).symm

#print axioms extend
#print axioms rows_sum

end OrbitTrace
