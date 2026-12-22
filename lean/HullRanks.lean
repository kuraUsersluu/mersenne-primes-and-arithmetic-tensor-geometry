import HullSupport
import HullFunctional

/-!
# Small rank and equality of linear functionals

Right kernels include the row belonging to the chosen column. A vector
of weight two in the left kernel supplies a right-kernel element outside
that row. For left kernels of codimension at most one the fixed-space
lemma then recovers the functional itself.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L]

local notation "𝕜" => ZMod 2
local notation "B" => Fin n → ZMod 2

variable (X : (Fin n → 𝕜) →ₗ[𝕜] L) (D : L →ₗ[𝕜] (Fin n → 𝕜))
  (h : ∀ u v, D (X u * X v) = u * v)
  (hn : 7 ≤ n) (f : L →ₗ[𝕜] 𝕜)

include h hn

theorem outside_row (A : Submodule 𝕜 L)
    (hd : n ≤ finrank 𝕜 (eligible X D f) + 2)
    (hs : ∀ j k : Fin n, j ≠ k → ∃ l, l ≠ j ∧ l ≠ k ∧
      (X (Pi.single j 1) - X (Pi.single k 1)) * X (Pi.single l 1) ∉ A) :
    ¬ rightKernel X D f ≤ A := by
  obtain ⟨j,k,hne,hv,hsupp⟩ := short_vector hn (eligible X D f) (coordinatesAt X f)
    hd (coordinate_relation X D f h)
  obtain ⟨l,hl,hl',hlout⟩ := hs j k hne
  let v : B := Pi.single j 1 - Pi.single k 1
  have hz : v l = 0 := by simp [v,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl']
  intro hle
  apply hlout
  rw [← map_sub]
  apply hle
  rw [mem_rightKernel]
  change D (X v * X (Pi.single l 1)) = 0 ∧ ∀ u, f (X u * (X v * X (Pi.single l 1))) = 0
  constructor
  · rw [h]
    funext r
    by_cases he : r = l
    · subst r
      simp [hz]
    · simp [Pi.single_eq_of_ne he]
  intro u
  rw [mul_left_comm, evaluate_column X D f h hv, hsupp l hl hl', zero_mul]

theorem small_rank [FiniteDimensional 𝕜 L]
    (hd : finrank 𝕜 (LinearMap.ker D) = n+1)
    (A : Submodule 𝕜 L) (ha : A ≤ rightKernel X D f) (hr : finrank 𝕜 A + 1 = n)
    (hs : ∀ j k : Fin n, j ≠ k → ∃ l, l ≠ j ∧ l ≠ k ∧
      (X (Pi.single j 1) - X (Pi.single k 1)) * X (Pi.single l 1) ∉ A) :
    n ≤ finrank 𝕜 (eligible X D f) + 1 := by
  have he := kernel_dimensions X D f hd
  have hr' := finrank_mono ha
  have ht := outside_row X D h hn f A (by omega) hs
  have := finrank_lt_finrank_of_lt (lt_of_le_not_ge ha ht)
  omega

theorem functionals_equal (g : L →ₗ[𝕜] 𝕜) (hf : f ≠ 0) (hg : g ≠ 0)
    (hr : n ≤ finrank 𝕜 (eligible X D f) + 1)
    (hs : n ≤ finrank 𝕜 (eligible X D g) + 1) :
    f = g := by
  obtain ⟨v,hv,hv',hnz,he⟩ :=
    fixed_overlap hn (eligible X D f) (eligible X D g) (coordinatesAt X f) (coordinatesAt X g)
      hr hs (by rw [coordinates_rank X D f h hf]; exact hr)
      (by rw [coordinates_rank X D g h hg]; exact hs)
      (coordinate_relation X D f h) (coordinate_relation X D g h)
  have hx : X v ≠ 0 := fun hh => hnz (input_injective X D h (hh.trans (map_zero X).symm))
  apply LinearMap.ext
  intro w
  have hf' := evaluate_factored X D f h hv (w / X v)
  have hg' := evaluate_factored X D g h hv' (w / X v)
  rw [he, ← hg', mul_div_cancel₀ _ hx] at hf'
  exact hf'

#print axioms outside_row
#print axioms small_rank
#print axioms functionals_equal

end BinaryHull
