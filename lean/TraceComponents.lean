import Mathlib.RingTheory.Trace.Basic
import MultProductComponents

/-!
# Trace forms on a finite collection of fields

These are the specializations with the trace on each factor.
In characteristic zero the trace of 1 is the field degree and is nonzero.
-/

namespace TraceSubrank

open Finset Module
variable (K : Type) [Field K] {ι : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

noncomputable def traceSum (S : Finset ι) (x y z : ∀ i, L i) : K :=
  ∑ i ∈ S, Algebra.trace K (L i) (x i * y i * z i)

def Diagonal (A : Finset ι) {J : Type} [DecidableEq J] (x y z : J → ∀ i, L i) : Prop :=
  ∀ i j k, traceSum K L A (x i) (y j) (z k) = if i = j ∧ j = k then 1 else 0

noncomputable def middle (S : Finset ι) (x z : ∀ i, L i) : (∀ i, L i) →ₗ[K] K :=
  MultProduct.middle K L (fun i => Algebra.trace K (L i)) S x z

noncomputable def pairing (S : Finset ι) (x : ∀ i, L i) :
    (∀ i : S, L i) →ₗ[K] (∀ i : S, L i) →ₗ[K] K :=
  MultProduct.pairing K L (fun i => Algebra.trace K (L i)) S x

theorem pairing_project (S : Finset ι) (x y z : ∀ i, L i) :
    pairing K L S x (project K L S y) (project K L S z) = traceSum K L S x y z :=
  MultProduct.pairing_project K L (fun i => Algebra.trace K (L i)) S x y z

theorem support_sum [∀ i, DecidableEq (L i)] (A : Finset ι) (x y z : ∀ i, L i) :
    traceSum K L (A.filter fun i => x i ≠ 0) x y z = traceSum K L A x y z :=
  MultProduct.support_sum K L (fun i => Algebra.trace K (L i)) A x y z

theorem remove [DecidableEq ι] {A S : Finset ι} (h : S ⊆ A) (x y z : ∀ i, L i)
    (hy : project K L S y = 0) :
    traceSum K L (A \ S) x y z = traceSum K L A x y z :=
  MultProduct.remove K L (fun i => Algebra.trace K (L i)) h x y z hy

variable [∀ i, FiniteDimensional K (L i)]

theorem trace_ne_zero [CharZero K] (i : ι) : Algebra.trace K (L i) ≠ 0 := by
  intro h
  have tr := Algebra.trace_algebraMap (R := K) (S := L i) 1
  rw [h, LinearMap.zero_apply, nsmul_eq_mul, mul_one] at tr
  exact (finrank_pos (R := K) (M := L i)).ne' (Nat.cast_eq_zero.mp tr.symm)

theorem nondegenerate [CharZero K] (S : Finset ι) (x : ∀ i, L i)
    (hx : ∀ i ∈ S, x i ≠ 0) (y : ∀ i : S, L i)
    (h : ∀ z, pairing K L S x y z = 0) : y = 0 :=
  MultProduct.nondegenerate K L (fun i => Algebra.trace K (L i)) S
    (fun i _ => trace_ne_zero K L i) x hx y h

#print axioms pairing_project
#print axioms support_sum
#print axioms trace_ne_zero
#print axioms nondegenerate
#print axioms dimension_bound

end TraceSubrank
