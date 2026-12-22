import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equality in the dimension bound for multiplication

The index none is singled out to normalize the two independent lists.
In the normalized lists the other indices give elements of the common
kernel of the output maps. They are a basis of that kernel in odd
degree at equality.
-/

namespace OddMultiplication

open Finset Module

section Field

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- A restriction of multiplication to a diagonal of size n + 1. -/
def Attains (n : ℕ) : Prop :=
  ∃ (x y : Option (Fin n) → L) (D : Option (Fin n) → L →ₗ[K] K),
    ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0

end Field

section Algebra

variable (K L : Type) [Field K] [CommRing L] [Algebra K L]

structure Normalized (n : ℕ) where
  x : Option (Fin n) → L
  y : Option (Fin n) → L
  D : Option (Fin n) → L →ₗ[K] K
  x₀ : x none = 1
  y₀ : y none = 1
  diag : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0

variable {K L} {n : ℕ}

/-- Normalize using inverses of the two distinguished inputs. In the first
list every unit remains a unit after normalization. -/
theorem normalize_units {x y : Option (Fin n) → L} {D : Option (Fin n) → L →ₗ[K] K}
    (hd : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (hx : ∀ i, IsUnit (x i)) (hy : IsUnit (y none)) :
    ∃ A : Normalized K L n, ∀ i : Fin n, IsUnit (A.x i) := by
  obtain ⟨a, ha⟩ := (hx none).exists_right_inv
  obtain ⟨b, hb⟩ := hy.exists_right_inv
  have hmul (i j k) :
      D k (x none * y none * (x i * a * (y j * b))) =
        if i = j ∧ j = k then 1 else 0 := by
    rw [mul_mul_mul_comm (x i) a, mul_comm (x i * y j),
      ← mul_assoc, mul_mul_mul_comm (x none), ha, hb, one_mul, one_mul, hd]
  refine ⟨⟨fun i => x i * a, fun j => y j * b,
    fun k => (D k).comp (LinearMap.mul K L (x none * y none)), ha, hb, hmul⟩, ?_⟩
  exact fun i => (hx i).mul (IsUnit.of_mul_eq_one_right _ ha)

namespace Normalized

variable (A : Normalized K L n)

def swap : Normalized K L n where
  x := A.y
  y := A.x
  D := A.D
  x₀ := A.y₀
  y₀ := A.x₀
  diag i j k := by
    rw [mul_comm,A.diag]
    split <;> split <;> first | rfl | grind

theorem x_zero (i : Fin n) (k : Option (Fin n)) : A.D k (A.x i) = 0 := by
  simpa [A.y₀] using A.diag i none k

theorem eval_x (a : Fin n → K) (k : Fin n) :
    A.D k ((∑ i : Fin n, a i • A.x i) * A.y k) = a k := by
  rw [sum_mul, map_sum, sum_eq_single k]
  · rw [smul_mul_assoc,map_smul,A.diag]
    simp
  · intro i _ hik
    rw [smul_mul_assoc,map_smul,A.diag]
    simp [hik]
  · simp

theorem sum_x_zero (a : Fin n → K) (k : Option (Fin n)) :
    A.D k (∑ i : Fin n, a i • A.x i) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul,A.x_zero,smul_zero]

private def assemble : ((Option (Fin n) → K) × (Fin n → K)) →ₗ[K] L where
  toFun a := (∑ i, a.1 i • (A.x i * A.y i)) + ∑ i, a.2 i • A.x i
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r a := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, mul_smul, RingHom.id_apply, smul_add, smul_sum]

private theorem read_first (a : (Option (Fin n) → K) × (Fin n → K)) (k : Option (Fin n)) :
    A.D k (A.assemble a) = a.1 k := by
  change A.D k ((∑ i, a.1 i • (A.x i * A.y i)) + ∑ i, a.2 i • A.x i) = _
  rw [map_add, A.sum_x_zero, add_zero, map_sum, sum_eq_single k]
  · rw [map_smul,A.diag]
    simp
  · intro i _ hik
    rw [map_smul,A.diag]
    simp [hik]
  · simp

private theorem assemble_injective : Function.Injective A.assemble := by
  apply (injective_iff_map_eq_zero A.assemble).mpr
  rintro ⟨u,v⟩ hv
  have hu : u = 0 := by
    funext k
    have h := A.read_first (u,v) k
    rw [hv, map_zero] at h
    exact h.symm
  subst u
  have hs : (∑ i, v i • A.x i) = 0 := by simpa [assemble] using hv
  exact Prod.ext rfl (show v = 0 by
    funext k
    rw [← A.eval_x v k,hs,zero_mul,map_zero]
    rfl)

theorem dimension [FiniteDimensional K L] (_A : Normalized K L n) :
    2 * n + 1 ≤ finrank K L := by
  have h := LinearMap.finrank_le_finrank_of_injective _A.assemble_injective
  rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    Fintype.card_option, Fintype.card_fin] at h
  omega

theorem expansion [FiniteDimensional K L] (hd : finrank K L = 2 * n + 1) (z : L) :
    ∃ (u : Option (Fin n) → K) (v : Fin n → K),
      z = (∑ i, u i • (A.x i * A.y i)) + ∑ i, v i • A.x i ∧
      ∀ k, A.D k z = u k := by
  have he : finrank K ((Option (Fin n) → K) × (Fin n → K)) = finrank K L := by
    rw [hd,finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
      Fintype.card_option, Fintype.card_fin]
    omega
  have hh := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp A.assemble_injective
  obtain ⟨⟨u,v⟩, rfl⟩ := hh z
  exact ⟨u,v,rfl,A.read_first (u,v)⟩

theorem kernel [FiniteDimensional K L] (hd : finrank K L = 2 * n + 1) (z : L)
    (hz : ∀ k, A.D k z = 0) :
    z = ∑ i : Fin n, A.D i (z * A.y i) • A.x i := by
  obtain ⟨u,v,he,h⟩ := A.expansion hd z
  have hu : u = 0 := funext fun k => (h k).symm.trans (hz k)
  rw [hu] at he
  simp only [Pi.zero_apply, zero_smul, sum_const_zero, zero_add] at he
  rw [he]
  exact sum_congr rfl fun i _ => by rw [A.eval_x]

end Normalized

end Algebra

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

theorem normalize (h : Attains K L n) : Nonempty (Normalized K L n) := by
  obtain ⟨x,y,D,hd⟩ := h
  have hx (i) : IsUnit (x i) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have hi := hd i i i
    simp [he] at hi
  have hy : IsUnit (y none) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have hi := hd none none none
    simp [he] at hi
  obtain ⟨A,_⟩ := normalize_units hd hx hy
  exact ⟨A⟩

theorem upper [FiniteDimensional K L] (h : Attains K L n) : 2*n + 1 ≤ finrank K L :=
  (normalize h).some.dimension

#print axioms normalize_units
#print axioms normalize
#print axioms Normalized.kernel
#print axioms upper

end OddMultiplication
