import MultProductUpper
import TraceComponents

/-!
# Upper bound for a product of trace forms

Each trace is nonzero in characteristic zero. Apply the general
upper bound for products of fields with nonzero linear functionals.
-/

namespace TraceSubrank

theorem upper (K : Type) [Field K] [CharZero K] {ι : Type} (L : ι → Type)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    (A : Finset ι) : ∀ (J : Type) [Fintype J] [DecidableEq J] (x y z : J → ∀ i, L i),
      Diagonal K L A x y z → Fintype.card J ≤ capacity K L A :=
  MultProduct.upper K L (fun i => Algebra.trace K (L i)) A (fun i _ => trace_ne_zero K L i)

#print axioms upper

end TraceSubrank
