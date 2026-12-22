import DiagonalCRT
import Mathlib.Algebra.Field.ZMod

/-!
# Changing only the diagonal entries

For the triple (i,j,h), the label is (r i * s j)/(r h * s h).
The exponent p q may vary with q. We clear the denominator in the
test Y and give its interpretation in the field at q.
-/

namespace Zhou.DiagonalCRT

open Finset

variable {ι : Type*}

/-- The integer indicator of the test with common multiplier v. -/
def Y (p : ℕ → ℕ) (r s : ι → ℕ) (v q : ℕ) (i j h : ι) : ℤ :=
  if (2 * (v * (r i * s j))^2)^(p q) % q = ((r h * s h)^2)^(p q) % q then 1 else 0

/-- The only entries of class zero on G are on the diagonal. -/
def Separated (G : Finset ℕ) (p : ℕ → ℕ) (r s : ι → ℕ) : Prop :=
  ∀ q ∈ G, ∀ i j h, (r i * s j)^(2*p q) % q = (r h * s h)^(2*p q) % q →
    i = j ∧ j = h

variable {C G S : Finset ℕ} {p : ℕ → ℕ} {r s : ι → ℕ} {v q : ℕ} {i j h : ι}

theorem Y_eq_one :
    Y p r s v q i j h = 1 ↔
      (2 * (v * (r i * s j))^2)^(p q) % q = ((r h * s h)^2)^(p q) % q := by
  simp [Y]

/-- At a prime q, the denominator must be a unit for the field test. -/
theorem Y_iff [Fact q.Prime] (hb : ¬q ∣ r h * s h) :
    Y p r s v q i j h = 1 ↔
      ((2 : ZMod q) * ((v : ZMod q) * (↑(r i * s j) / ↑(r h * s h)))^2)^(p q) = 1 := by
  have hn : ((r h * s h : ℕ) : ZMod q) ≠ 0 :=
    fun hz => hb ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [Y_eq_one, ← ZMod.natCast_eq_natCast_iff', ← mul_div_assoc, div_pow,
    ← mul_div_assoc, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hn))]
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_two]

/-- This is the power test for the zero class in the quotient by the
kernel of the (2p)-th power map. -/
theorem zero_class_iff [Fact q.Prime] {a b : ℕ} (hb : ¬q ∣ b) (n : ℕ) :
    a^(2*n) % q = b^(2*n) % q ↔ ((a : ZMod q) / (b : ZMod q))^(2*n) = 1 := by
  have hn : (b : ZMod q) ≠ 0 := fun hz => hb ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← ZMod.natCast_eq_natCast_iff', div_pow, div_eq_one_iff_eq (pow_ne_zero _ hn),
    Nat.cast_pow, Nat.cast_pow]

private theorem unchanged (hv : v ≡ 1 [MOD q]) :
    Y p r s v q i j h = Y p r s 1 q i j h := by
  have e : (2 * (v * (r i * s j))^2)^(p q) % q =
           (2 * (1 * (r i * s j))^2)^(p q) % q :=
    (((hv.mul_right _).pow 2).mul_left 2).pow _
  rw [Y, Y, e]

variable [DecidableEq ι]

/-- The same integer v works at all primes and all triples. -/
structure Realizes (C S : Finset ℕ) (p : ℕ → ℕ) (r s : ι → ℕ) (v : ℕ) : Prop
    extends Multiplier C v where
  subset : S ⊆ C
  change : ∀ q ∈ C, ∀ i j h,
    Y p r s v q i j h - Y p r s 1 q i j h =
      if q ∈ S ∧ i = j ∧ j = h then 1 else 0

theorem selected (hsep : Separated G p r s) (hq : q ∈ G) (hv : 2 * v^2 ≡ 1 [MOD q])
    (i j h : ι) :
    Y p r s v q i j h = if i = j ∧ j = h then 1 else 0 := by
  have e : (2 * (v * (r i * s j))^2)^(p q) % q = (r i * s j)^(2*p q) % q := by
    rw [mul_pow v (r i * s j) 2, ← mul_assoc 2 (v^2), pow_mul (r i * s j)]
    simpa only [one_mul] using (hv.mul_right ((r i * s j)^2)).pow (p q)
  rw [Y, e, ← pow_mul]
  have iff_diag : (r i * s j)^(2*p q) % q = (r h * s h)^(2*p q) % q ↔
      i = j ∧ j = h := by
    refine ⟨hsep q hq i j h, ?_⟩
    rintro ⟨rfl, rfl⟩
    rfl
  simp only [iff_diag]

/-- Fix the labels and G first. The two hypotheses on the table are
initial failure everywhere on G and separation off the diagonal.
Outside G even the original diagonal tests may be arbitrary. -/
theorem realization (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2) (hG : G ⊆ C)
    (hsq : ∀ q ∈ G, ∃ α : ℕ, α^2 % q = 2 % q)
    (hmiss : ∀ q ∈ G, ∀ i j h, Y p r s 1 q i j h = 0)
    (hsep : Separated G p r s) :
    ∀ S ⊆ G, ∃ v : ℕ, Realizes C S p r s v := by
  intro S hS
  have hSC : S ⊆ C := hS.trans hG
  obtain ⟨v, hv, hon, hoff⟩ := common_multiplier hp hSC (fun q hq => hsq q (hS hq))
  refine ⟨v, ⟨hv, hSC, ?_⟩⟩
  intro q hq i j h
  by_cases hs : q ∈ S
  · rw [selected hsep (hS hs) (hon q hs), hmiss q (hS hs) i j h, sub_zero]
    simp only [hs, true_and]
  · rw [unchanged (hoff q hq hs), sub_self, if_neg (fun h => hs h.1)]

#print axioms Y_eq_one
#print axioms Y_iff
#print axioms zero_class_iff
#print axioms selected
#print axioms realization

end Zhou.DiagonalCRT
