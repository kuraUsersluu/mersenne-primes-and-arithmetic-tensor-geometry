import CandidateGroup
import PowerTests
import CandidateGroupRoot

/-!
# The target class, its translates and the integer tests

The sole condition on the prime q needed for the target is its residue
modulo eight. A rational label is evaluated as a quotient of two units,
so a zero denominator or numerator modulo q is excluded.
-/

namespace Zhou.Candidates

variable {p q : ℕ} [Fact q.Prime]

/-- The class c_*(q) in the papers. -/
noncomputable def target (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) : G p q :=
  ((unit_square h8).choose : G p q)⁻¹

/-- Any square root may be used in the definition. -/
theorem target_eq (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (α : (ZMod q)ˣ) (ha : (α : ZMod q)^2 = 2) :
    target p h8 = (α : G p q)⁻¹ := by
  rw [target, inv_inj, class_eq_iff, Units.ext_iff, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, pow_mul, pow_mul, (unit_square h8).choose_spec, ha]

theorem target_iff (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) (t : (ZMod q)ˣ) :
    (t : G p q) = target p h8 ↔ (2 * (t : ZMod q)^2)^p = 1 := by
  rw [target, eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul,
    QuotientGroup.eq_one_iff, MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff,
    Units.val_one, Units.val_pow_eq_pow_val, Units.val_mul, pow_mul _ 2 p, mul_pow,
    (unit_square h8).choose_spec, mul_comm ((t : ZMod q)^2)]

theorem cast_one (n : ℕ) : (n : ZMod q) = 1 ↔ n % q = 1 := by
  rw [← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt]

theorem target_divisor_iff (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    target p h8 = 1 ↔ q ∣ 2^p - 1 := by
  rw [PowerTests.mersenne_iff (Fact.out : q.Prime).one_lt, ← cast_one,
    Nat.cast_pow, Nat.cast_two, eq_comm]
  simpa using target_iff p h8 1

/-- The shifted class c_v(q) of the paper on compatible targets. -/
noncomputable def shifted (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (v : (ZMod q)ˣ) : G p q :=
  target p h8 / (v : G p q)

theorem shifted_iff (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) (v t : (ZMod q)ˣ) :
    (t : G p q) = shifted p h8 v ↔
    (2 * ((v : ZMod q) * (t : ZMod q))^2)^p = 1 := by
  rw [shifted, eq_div_iff_mul_eq', ← QuotientGroup.mk_mul, target_iff,
    Units.val_mul, mul_comm (t : ZMod q)]

theorem shifted_one_iff (p : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) (v : (ZMod q)ˣ) :
    shifted p h8 v = 1 ↔ (2 * (v : ZMod q)^2)^p = 1 := by
  rw [shifted, div_eq_one, eq_comm, target_iff]

/-- Shifting the target leaves the number of representatives unchanged. -/
theorem shifted_fibre_card (h : 2*p ∣ q-1) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (c : G p q) :
    Nat.card {v : (ZMod q)ˣ // shifted p h8 v = c} = 2*p := by
  have ht (v : (ZMod q)ˣ) : shifted p h8 v = c ↔ (v : G p q) = target p h8 / c := by
    exact (div_eq_iff_comm (a := target p h8) (b := (v : G p q)) (c := c)).trans eq_comm
  simp_rw [ht]
  exact fibre_card h _

#print axioms target_eq
#print axioms target_iff
#print axioms cast_one
#print axioms target_divisor_iff
#print axioms shifted_iff
#print axioms shifted_one_iff
#print axioms shifted_fibre_card

end Zhou.Candidates
