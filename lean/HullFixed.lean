import ProductProjection
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Agreement of two binary linear maps

On a subspace V of the n coordinates assume the cross relations
φ(v) w = φ(w) v, with pointwise multiplication. If V and its image have
codimension at most one, φ fixes a space of codimension at most three.
-/

namespace BinaryHull

open Module Submodule ProductSpaces

variable {n : ℕ}

local notation "𝕜" => ZMod 2
local notation "B" => Fin n → ZMod 2

theorem coordinate_rank : finrank 𝕜 (B) = n := by
  rw [Module.finrank_pi,Fintype.card_fin]

theorem cut_rank (V W : Submodule 𝕜 (B)) (φ : (B) →ₗ[𝕜] (B)) :
    finrank 𝕜 V + finrank 𝕜 W ≤ finrank 𝕜 ↥(V ⊓ W.comap φ) + n := by
  let g := W.mkQ.comp φ
  have h := dimension_map_kernel g V
  have h₁ := finrank_le (V.map g)
  have h₂ := W.finrank_quotient_add_finrank
  rw [coordinate_rank] at h₂
  rw [show LinearMap.ker g = W.comap φ by unfold g; rw [LinearMap.ker_comp, ker_mkQ]] at h
  omega

private theorem binary_eq : ∀ a b x y : 𝕜, a * a = b * x → b * b = y * a → a = b := by
  decide

theorem fixed_codimension (c : ℕ) (V : Submodule 𝕜 (B)) (φ : (B) →ₗ[𝕜] (B))
    (hr : n ≤ finrank 𝕜 V + c) (hi : n ≤ finrank 𝕜 (V.map φ) + c)
    (hs : ∀ u ∈ V, ∀ v ∈ V, φ u * v = φ v * u) :
    ∃ T : Submodule 𝕜 (B), T ≤ V ∧ n ≤ finrank 𝕜 T + 3*c ∧ ∀ v ∈ T, φ v = v := by
  let P := V ⊓ V.map φ
  let Q := V ⊓ V.comap φ
  have h₁ : n ≤ finrank 𝕜 P + 2*c := by
    have hm := finrank_le (V ⊔ V.map φ)
    rw [coordinate_rank] at hm
    have hp := finrank_sup_add_finrank_inf_eq V (V.map φ)
    change n ≤ finrank 𝕜 ↥(V ⊓ V.map φ) + 2*c
    omega
  have h₂ : n ≤ finrank 𝕜 Q + 2*c := by
    have := cut_rank V V φ
    unfold Q
    omega
  refine ⟨P ⊓ Q,inf_le_left.trans (show P ≤ V from inf_le_left),?_,?_⟩
  · have hm : finrank 𝕜 ↥(P ⊔ Q) ≤ finrank 𝕜 V :=
      finrank_mono (sup_le inf_le_left inf_le_left)
    have hq := cut_rank V V φ
    change finrank 𝕜 V + finrank 𝕜 V ≤ finrank 𝕜 Q + n at hq
    have := finrank_sup_add_finrank_inf_eq P Q
    omega
  · intro v hv
    have hv₁ : v ∈ V := hv.1.1
    have hv₂ : φ v ∈ V := hv.2.2
    obtain ⟨u,hu,he⟩ : ∃ u ∈ V, φ u = v := hv.1.2
    have he₁ := hs u hu v hv₁
    rw [he] at he₁
    have he₂ := hs v hv₁ (φ v) hv₂
    funext j
    exact (binary_eq (v j) (φ v j) (u j) (φ (φ v) j)
      (congrFun he₁ j) (congrFun he₂ j)).symm

theorem fixed_subspace (V : Submodule 𝕜 (B)) (φ : (B) →ₗ[𝕜] (B))
    (hr : n ≤ finrank 𝕜 V + 1) (hi : n ≤ finrank 𝕜 (V.map φ) + 1)
    (hs : ∀ u ∈ V, ∀ v ∈ V, φ u * v = φ v * u) :
    ∃ T : Submodule 𝕜 (B), T ≤ V ∧ n ≤ finrank 𝕜 T + 3 ∧ ∀ v ∈ T, φ v = v := by
  exact fixed_codimension 1 V φ hr hi hs

theorem fixed_overlap (hn : 7 ≤ n) (V W : Submodule 𝕜 (B)) (φ ψ : (B) →ₗ[𝕜] (B))
    (hv : n ≤ finrank 𝕜 V + 1) (hw : n ≤ finrank 𝕜 W + 1)
    (hx : n ≤ finrank 𝕜 (V.map φ) + 1) (hy : n ≤ finrank 𝕜 (W.map ψ) + 1)
    (hs : ∀ u ∈ V, ∀ v ∈ V, φ u * v = φ v * u)
    (ht : ∀ u ∈ W, ∀ v ∈ W, ψ u * v = ψ v * u) :
    ∃ v ∈ V, v ∈ W ∧ v ≠ 0 ∧ φ v = ψ v := by
  obtain ⟨P,hp,hd,hp'⟩ := fixed_subspace V φ hv hx hs
  obtain ⟨Q,hq,he,hq'⟩ := fixed_subspace W ψ hw hy ht
  have hn : P ⊓ Q ≠ ⊥ := by
    intro h
    have hs' := finrank_sup_add_finrank_inf_eq P Q
    rw [h,finrank_bot] at hs'
    have hm := finrank_le (P ⊔ Q)
    rw [coordinate_rank] at hm
    omega
  obtain ⟨v,hv',hne⟩ := exists_mem_ne_zero_of_ne_bot hn
  exact ⟨v,hp hv'.1,hq hv'.2,hne,(hp' v hv'.1).trans (hq' v hv'.2).symm⟩

#print axioms cut_rank
#print axioms fixed_codimension
#print axioms fixed_subspace
#print axioms fixed_overlap

end BinaryHull
