import HullPlaneDual

/-!
# Representatives for a two-dimensional quotient

For a fixed column xⱼ, split off the intersection of xⱼX with ker D.
The projection realizes the quotient as an actual subspace of ker D.
-/

namespace BinaryHull.Plane

open Module Submodule ProductSpaces

local notation "K" => ZMod 2

variable {n : ℕ} {L : Type} [Field L] [Algebra K L]
  (X : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
  (h : ∀ u v, D (X u * X v) = u * v)

/-- A linear projection with prescribed kernel. -/
noncomputable def cut (A : Submodule K L) : L →ₗ[K] L :=
  LinearMap.id - A.subtype.comp A.subtype.leftInverse

theorem sub_cut_mem (A : Submodule K L) (u : L) : u - cut A u ∈ A := by
  change u - (u - (A.subtype.leftInverse u : L)) ∈ A
  rw [sub_sub_cancel]
  exact (A.subtype.leftInverse u).property

theorem cut_eq_zero (A : Submodule K L) (u : L) : cut A u = 0 ↔ u ∈ A := by
  constructor
  · intro hu
    simpa only [hu, sub_zero] using sub_cut_mem A u
  intro hu
  change u - (A.subtype.leftInverse u : L) = 0
  have he : A.subtype.leftInverse u = ⟨u, hu⟩ :=
    LinearMap.leftInverse_apply_of_inj A.ker_subtype (⟨u, hu⟩ : A)
  rw [he]
  exact sub_self _

theorem cut_fixed (A : Submodule K L) (u : L) : cut A (cut A u) = cut A u := by
  have hz := (cut_eq_zero _ _).mpr (sub_cut_mem A u)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

/-- The subspace xⱼX ∩ ker D. -/
def rowSpace (j : Fin n) : Submodule K L :=
  (LinearMap.range X).map (LinearMap.mulLeft K (column X j)) ⊓ LinearMap.ker D

/-- Representatives of ker D modulo the j-th row space. -/
noncomputable def plane (j : Fin n) : Submodule K L :=
  (LinearMap.ker D).map (cut (rowSpace X D j))

theorem plane_le_kernel (j : Fin n) : plane X D j ≤ LinearMap.ker D := by
  rintro _ ⟨u, hu, rfl⟩
  have hs := (sub_cut_mem (rowSpace X D j) u).2
  simpa only [sub_sub_cancel] using (LinearMap.ker D).sub_mem hu hs

theorem plane_fixed {j : Fin n} {u : L} (hu : u ∈ plane X D j) :
    cut (rowSpace X D j) u = u := by
  obtain ⟨v, _, rfl⟩ := hu
  exact cut_fixed _ _

include h in
theorem row_rank (j : Fin n) : finrank K (rowSpace X D j) + 1 = n := by
  let T := (LinearMap.range X).map (LinearMap.mulLeft K (column X j))
  have hi : T.map D = span K {Pi.single j 1} := by
    simpa only [pairSpace, sup_idem, Set.insert_eq_of_mem (Set.mem_singleton _)] using
      pair_output X D h j j
  have he : (Pi.single j 1 : Fin n → K) ≠ 0 := fun h' => by
    have := congrFun h' j
    simp at this
  have hr := dimension_map_kernel D T
  have ht : finrank K T = n := by
    rw [show T = (LinearMap.range X).map (LinearMap.mulLeft K (column X j)) from rfl,
      translate_dim _ (column_ne_zero X D h j), input_rank X D h]
  rw [hi, finrank_span_singleton he, ht, add_comm] at hr
  exact hr

variable (hn : 7 ≤ n) [FiniteDimensional K L] (hd : finrank K L = 2 * n + 1)

include h hn hd in
theorem plane_rank (j : Fin n) : finrank K (plane X D j) = 2 := by
  have he : LinearMap.ker (cut (rowSpace X D j)) = rowSpace X D j := by
    ext u
    exact cut_eq_zero _ _
  have hr := dimension_map_kernel (cut (rowSpace X D j)) (LinearMap.ker D)
  have hle : rowSpace X D j ≤ LinearMap.ker D := inf_le_right
  rw [he, inf_eq_right.mpr hle, kernel_rank X D h hn hd] at hr
  have hs := row_rank X D h j
  unfold plane
  omega

#print axioms sub_cut_mem
#print axioms cut_eq_zero
#print axioms cut_fixed
#print axioms plane_le_kernel
#print axioms plane_fixed
#print axioms row_rank
#print axioms plane_rank

end BinaryHull.Plane
