import ProductShift
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# The linear Cauchy–Davenport bound

The shifted pair A + xB and B ∩ x⁻¹A has the same sum of dimensions
and a smaller second summand. Its product lies in the original product.
The argument applies both to finite extensions with no intermediate field
and to extensions with relatively algebraically closed ground field.
-/

namespace ProductSpaces

open Module Submodule

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem finite_product (A B : Submodule K E)
    [FiniteDimensional K A] [FiniteDimensional K B] :
    FiniteDimensional K (A * B) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite K A)).mul
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B)))

theorem shift_product (A B : Submodule K E) (x : E) :
    (A ⊔ B.map (LinearMap.mulLeft K x)) *
      (B ⊓ A.comap (LinearMap.mulLeft K x)) ≤ A * B := by
  rw [Submodule.sup_mul]
  refine sup_le (Submodule.mul_le.mpr fun _ ha _ hc => mul_mem_mul ha hc.1) ?_
  apply Submodule.mul_le.mpr
  rintro _ ⟨b,hb,rfl⟩ c hc
  change x * b * c ∈ A * B
  rw [mul_right_comm]
  exact mul_mem_mul (show x * c ∈ A from hc.2) hb

theorem shift_sum (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B]
    {x : E} (hx : x ≠ 0) :
    finrank K ↥(A ⊔ B.map (LinearMap.mulLeft K x)) +
      finrank K ↥(B ⊓ A.comap (LinearMap.mulLeft K x)) = finrank K A + finrank K B := by
  have hd := finrank_sup_add_finrank_inf_eq A (B.map (LinearMap.mulLeft K x))
  rwa [inf_comm, map_inf_eq_map_inf_comap, translate_dim _ hx, translate_dim _ hx] at hd

private theorem lower_aux
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥ ∨ F = ⊤)
    (n : ℕ) (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B]
    (hn : finrank K B ≤ n) (ha : A ≠ ⊥) (hb : B ≠ ⊥) (ht : A * B ≠ ⊤) :
    finrank K A + finrank K B ≤ finrank K (A * B) + 1 := by
  induction n generalizing A B with
  | zero =>
    haveI := finite_product A B
    have h := product_dim_left A B hb
    omega
  | succ n ih =>
    haveI := finite_product A B
    by_cases hd : 1 < finrank K B
    · have hA : A ≠ ⊤ := by
        obtain ⟨b,hm,hz⟩ := exists_mem_ne_zero_of_ne_bot hb
        intro he
        apply ht
        apply top_unique
        intro y _
        have hg : y/b ∈ A := by rw [he]; trivial
        simpa only [div_mul_cancel₀ _ hz] using mul_mem_mul hg hm
      obtain ⟨x,hx,⟨b,hb₁,hb₂,hxb⟩,c,hc,hxc⟩ := exists_shift hp A B ha hA hb hd
      let A' := A ⊔ B.map (LinearMap.mulLeft K x)
      let B' := B ⊓ A.comap (LinearMap.mulLeft K x)
      have hA' : A' ≠ ⊥ := fun he => ha (bot_unique
        ((show A ≤ A' from le_sup_left).trans he.le))
      have hB' : B' ≠ ⊥ := by
        intro he
        have hh : b ∈ B' := ⟨hb₁,hxb⟩
        rw [he] at hh
        exact hb₂ hh
      have hlt : B' < B := lt_of_le_not_ge inf_le_left fun he => hxc (he hc).2
      have hdim := finrank_lt_finrank_of_lt hlt
      have hsub : A' * B' ≤ A * B := shift_product A B x
      have hnt : A' * B' ≠ ⊤ := fun he => ht (top_unique (he.ge.trans hsub))
      have hi := ih A' B' (by omega) hA' hB' hnt
      rw [← shift_sum A B hx]
      exact hi.trans (Nat.add_le_add_right (finrank_mono hsub) 1)
    · have h := product_dim_left A B hb
      omega

/-- Unless the product fills the field, its dimension is at least the
sum of the two dimensions minus one. -/
theorem product_lower
    (hp : ∀ F : IntermediateField K E, FiniteDimensional K F → F = ⊥ ∨ F = ⊤)
    (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (ht : A * B ≠ ⊤) :
    finrank K A + finrank K B ≤ finrank K (A * B) + 1 :=
  lower_aux hp _ A B le_rfl ha hb ht

theorem cauchy_davenport [FiniteDimensional K E]
    (hp : ∀ F : IntermediateField K E, F = ⊥ ∨ F = ⊤)
    (A B : Submodule K E) (ha : A ≠ ⊥) (hb : B ≠ ⊥) :
    min (finrank K E) (finrank K A + finrank K B - 1) ≤ finrank K (A * B) := by
  by_cases ht : A * B = ⊤
  · rw [ht,finrank_top]
    exact min_le_left _ _
  have h := product_lower (fun F _ => hp F) A B ha hb ht
  omega

#print axioms shift_product
#print axioms shift_sum
#print axioms product_lower
#print axioms cauchy_davenport

end ProductSpaces
