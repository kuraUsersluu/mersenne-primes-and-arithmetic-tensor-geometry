import DiagonalCRTPowers
import CandidateGroupFractions

/-!
# Realization on a fixed table of candidate primes

Both results choose one integer after S has been specified. The second
uses twelfth powers and the exclusion of the power residue at 24.
The selection of the primes and labels in the paper precedes this step.
-/

namespace Zhou.DiagonalCRT

open Finset Zhou.Candidates

variable {ι : Type*} {C G : Finset ℕ} {p : ℕ → ℕ}

/-- The field test Y is the test against the translated target in the
actual quotient of units. The group law here is multiplicative. -/
theorem Y_eq_class {r s : ι → ℕ} {v q : ℕ} [Fact q.Prime] {i j h : ι}
    (h8 : q % 8 = 1 ∨ q % 8 = 7) (hv : v.Coprime q)
    (ha : (r i * s j).Coprime q) (hb : (r h * s h).Coprime q) :
    Y p r s v q i j h = 1 ↔
      ((ZMod.unitOfCoprime (r i * s j) ha / ZMod.unitOfCoprime (r h * s h) hb :
        (ZMod q)ˣ) : Zhou.Candidates.G (p q) q) =
        shifted (p q) h8 (ZMod.unitOfCoprime v hv) :=
  Y_eq_one.trans (shifted_fraction_iff h8 hv ha hb).symm

/-- The zero class of an entry is the identity in the multiplicative
notation. This congruence is the one used in Separated. -/
theorem class_zero {q a b : ℕ} [Fact q.Prime] (n : ℕ) (ha : a.Coprime q)
    (hb : b.Coprime q) :
    ((ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime b hb :
      (ZMod q)ˣ) : Zhou.Candidates.G n q) = 1 ↔ a^(2*n) % q = b^(2*n) % q := by
  have hn := (Fact.out : q.Prime).coprime_iff_not_dvd.mp hb.symm
  rw [zero_class_iff hn, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, powMonoidHom_apply,
    Units.ext_iff, Units.val_one, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]

variable [DecidableEq ι]

/-- The congruence condition on candidate primes supplies the roots of 2. -/
theorem realization_mod_eight {r s : ι → ℕ}
    (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2) (hG : G ⊆ C)
    (h8 : ∀ q ∈ G, q % 8 = 1 ∨ q % 8 = 7)
    (hmiss : ∀ q ∈ G, ∀ i j h, Y p r s 1 q i j h = 0)
    (hsep : Separated G p r s) :
    ∀ S ⊆ G, ∃ v : ℕ, Realizes C S p r s v := by
  refine realization hp hG ?_ hmiss hsep
  intro q hq
  letI : Fact q.Prime := ⟨(hp q (hG hq)).1⟩
  obtain ⟨α, hα⟩ := unit_square (h8 q hq)
  refine ⟨(α : ZMod q).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_two]
  exact hα

/-- With labels aᵢ¹² and bᵢ¹² only the separation of the products
before taking twelfth powers remains to be checked at exponent 24p. -/
theorem twelfth_powers {a b : ι → ℕ}
    (hp : ∀ q ∈ C, Nat.Prime q ∧ q ≠ 2) (hG : G ⊆ C)
    (hQ : PowerCondition G p) (hu : ∀ q ∈ C, ∀ i, ¬q ∣ a i ∧ ¬q ∣ b i)
    (hsep : ∀ q ∈ G, ∀ i j h,
      (a i * b j)^(24*p q) % q = (a h * b h)^(24*p q) % q → i = j ∧ j = h) :
    (∀ q ∈ G, ∀ i j h, Y p (fun t => a t ^ 12) (fun t => b t ^ 12) 1 q i j h = 0) ∧
    ∀ S ⊆ G, ∃ v : ℕ, Realizes C S p (fun t => a t ^ 12) (fun t => b t ^ 12) v := by
  have hmiss := twelfth_misses hp hG hQ hu
  exact ⟨hmiss, realization_mod_eight hp hG (fun q hq => Or.inl (hQ.mod_eight q hq))
    hmiss (twelfth_separated.mpr hsep)⟩

#print axioms Y_eq_class
#print axioms class_zero
#print axioms realization_mod_eight
#print axioms twelfth_powers

end Zhou.DiagonalCRT
