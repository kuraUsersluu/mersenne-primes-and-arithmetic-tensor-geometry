import HullDiagonal
import HullSpecializeBound
import BinaryTable

/-!
# The square of a binary subspace

Take the list x of field elements as input. The hypothesis is linear
independence of their squares in the quotient by all mixed products.
The dimension bounds use the span of the actual products in the field.
-/

namespace BinaryHull

open Module Submodule
local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L]

def offDiagonal (x : Fin n → L) : Submodule K L :=
  span K {a : L | ∃ i j : Fin n, i ≠ j ∧ a = x i * x j}

theorem list_bounds (x : Fin n → L)
    (hx : LinearIndependent K (fun i => (offDiagonal x).mkQ (x i ^ 2))) :
    (2 ≤ n → 7*n ≤ 3*finrank K (span K (Set.range x) * span K (Set.range x)) + 6) ∧
    (7 ≤ n → 2*n+2 ≤ finrank K (span K (Set.range x) * span K (Set.range x))) := by
  let X := Fintype.linearCombination K x
  have hx' : column X = x := by
    funext i
    simp [column,X,Fintype.linearCombination_apply_single]
  have hm : mixedSpace X = offDiagonal x := by
    unfold mixedSpace offDiagonal
    rw [hx']
  have hi : LinearIndependent K (fun i => (mixedSpace X).mkQ (column X i ^ 2)) := by
    rw [hm,hx']
    exact hx
  obtain ⟨D,h⟩ := (independent_iff X).mp hi
  rw [← Fintype.range_linearCombination K x]
  exact ⟨square_growth_any X D h, square_lower_any X D h⟩

#print axioms list_bounds

end BinaryHull

namespace BinarySubrank

open Module

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]

theorem Common.rate (h : Common L n) :
    n ≤ 3*(finrank (ZMod 2) L+2)/7 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨X,D,hD⟩ := h
    have hg := BinaryHull.square_growth X D hD hn
    have hl := Submodule.finrank_le (LinearMap.range X * LinearMap.range X)
    omega
  have hd := Module.finrank_pos (R := ZMod 2) (M := L)
  omega

theorem rate [CharP L 2] : commonSubrank L ≤ 3*(finrank (ZMod 2) L+2)/7 :=
  Common.rate commonSubrank_greatest.1

#print axioms Common.rate
#print axioms rate

end BinarySubrank
