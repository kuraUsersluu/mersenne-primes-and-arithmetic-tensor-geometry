import BinaryPlanes
import BinaryRemainder

/-!
# A column common to the three lists

At such an index the products in one row involve only the two
columns being multiplied. The row obstruction over the binary
field already applies to three finite columns.
-/

namespace BinarySubrank.Lists

open Module Finset

variable {J L : Type} [Fintype J] [DecidableEq J] [Field L]
  [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
  {φ : L →ₗ[ZMod 2] ZMod 2} {x y z : J → L} (h : Lists φ x y z)
  (hd : finrank (ZMod 2) L = 2 * Fintype.card J + 2)

include h hd

theorem shared_product (hyz : space (ZMod 2) y ≠ space (ZMod 2) z)
    {i j : J} (hxy : x i = y i) (hxz : x i = z i) (hij : i ≠ j) :
    x i * x j ∈ space (ZMod 2) x := by
  apply h.in_first hd hyz
  · refine ⟨by rw [hxz,h.cycle.cycle.xy],fun k => ?_⟩
    rw [hxz,h.cycle.cycle.diag,if_neg (fun e => hij e.1)]
  · refine ⟨by rw [hxy,h.swap12.xy],fun k => ?_⟩
    rw [hxy,h.swap12.diag,if_neg (fun e => hij e.1)]

variable [CharP L 2]

theorem no_shared (hn : 3 ≤ Fintype.card J)
    (hyz : space (ZMod 2) y ≠ space (ZMod 2) z)
    (hxz : space (ZMod 2) x ≠ space (ZMod 2) z)
    {i : J} (hy : x i = y i) (hz : x i = z i) : False := by
  apply no_line hn h.independent i
  intro j hij
  let c (k : J) := φ (x i * x j * y k * z k)
  refine ⟨c i,c j,?_⟩
  calc
    x i * x j = ∑ k, c k • x k := h.expand (h.shared_product hd hyz hy hz hij)
    _ = ∑ k ∈ ({i,j} : Finset J), c k • x k := by
      symm
      apply sum_subset (subset_univ _)
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      have hm := h.swap12.shared_product hd hxz hy.symm (hy.symm.trans hz) (Ne.symm hk.1)
      have he : c k = 0 := by
        unfold c
        rw [mul_right_comm (x i) (x j),hy]
        exact h.swap12.entry hm (Ne.symm hk.2)
      rw [he,zero_smul]
    _ = _ := by rw [sum_insert (by simpa using hij),sum_singleton]

#print axioms shared_product
#print axioms no_shared

end BinarySubrank.Lists
