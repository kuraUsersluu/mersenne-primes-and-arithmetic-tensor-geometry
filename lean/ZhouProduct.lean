import Dyadic
import Batch
import QuadraticLL

/-!
Dyadic product criterion for Zhou's fourth block (numbering starts at zero).
The input G is defined by integer arithmetic, without a primality filter.
The equivalence does not assert that the two right-hand conditions hold.
-/
namespace ZhouProduct
open Dyadic ProductCount

/-- Lemma on the common divisor for any list in [A,2A), including repetitions. -/
theorem product {A : Nat} {ds : List Nat} (ha : 3 ≤ A)
    (hd : ∀ d ∈ ds, A ≤ d ∧ d < 2*A) :
    Nat.gcd (R ds) (Batch.Q QuadraticLL.s ds) = R (ds.filter Zhou.hit) :=
  Batch.gcd_eq QuadraticLL.s rfl (fun _ => rfl) QuadraticLL.primeDivisor
    QuadraticLL.primeMersenne ha hd

def G (i : Nat) : Nat :=
  Nat.gcd (R (candidates i)) (Batch.Q QuadraticLL.s (candidates i))

theorem extract (i : Nat) (hi : 2 ≤ i) : G i = R (slot i) :=
  Batch.gcd_dyadic QuadraticLL.s rfl (fun _ => rfl)
    QuadraticLL.primeDivisor QuadraticLL.primeMersenne hi

theorem fourth : Zhou.count 4 = 31 ↔ test G 16 16 31 :=
  fourth_test G extract

private theorem simplify_numbers (r z : Nat) :
    ((2^31 * r^2)%135 = 2^(bits r)%135 ∧ z < 2^(16+16)*31) ↔
    ((38 * r^2)%135 = 2^(bits r)%135 ∧ z < 133143986176) := by
  rw [Nat.mul_mod (2^31), show 2^31 % 135 = 38 by decide, Nat.mul_mod_mod]

theorem fourth_explicit : Zhou.count 4 = 31 ↔
    (38 * totalProduct G 16 16 ^ 2) % 135 = 2^(bits (totalProduct G 16 16)) % 135 ∧
    weightedBits G 16 16 < 133143986176 :=
  fourth.trans (simplify_numbers (totalProduct G 16 16) (weightedBits G 16 16))

theorem refute (h : (38 * totalProduct G 16 16 ^ 2) % 135 ≠ 2^(bits (totalProduct G 16 16)) % 135 ∨
                  133143986176 ≤ weightedBits G 16 16) : ¬ Zhou.Conjecture := by
  intro hc
  have h4 : Zhou.count 4 = 31 := hc 4
  have ⟨h1,h2⟩ := fourth_explicit.mp h4
  exact h.elim (fun h0 => h0 h1) (fun h0 => Nat.not_le_of_lt h2 h0)

#print axioms product
#print axioms extract
#print axioms fourth
#print axioms fourth_explicit
#print axioms refute
end ZhouProduct
