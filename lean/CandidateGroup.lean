import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic

/-!
# The quotient at a candidate prime

The papers write G_q additively. Here multiplication of classes is their
sum, and the image of the d-th power map is dG_q. We use the actual
quotient of the units of ZMod q by the kernel of the (2p)-th power map.
-/

namespace Zhou.Candidates

/-- For q = k*p + 1 with k even this group has k/2 elements. -/
abbrev G (p q : ℕ) :=
  (ZMod q)ˣ ⧸ (powMonoidHom (2*p) : (ZMod q)ˣ →* (ZMod q)ˣ).ker

variable {p q k d : ℕ}

/-- Equality of classes can be tested before taking the quotient. -/
theorem class_eq_iff (p : ℕ) (u v : (ZMod q)ˣ) :
    (u : G p q) = (v : G p q) ↔ u ^ (2*p) = v ^ (2*p) := by
  rw [QuotientGroup.eq_iff_div_mem, MonoidHom.mem_ker, powMonoidHom_apply,
    div_pow, div_eq_one]

theorem class_pow_eq_one (p : ℕ) (u : (ZMod q)ˣ) (n : ℕ) :
    (u : G p q) ^ n = 1 ↔ (u ^ (2*p)) ^ n = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker,
    powMonoidHom_apply, ← pow_mul, Nat.mul_comm n, pow_mul]

/-- In particular the inverse of a square root and the inverse of its
negative represent the same class. -/
theorem neg_one_class (p q : ℕ) : ((-1 : (ZMod q)ˣ) : G p q) = 1 := by
  rw [QuotientGroup.eq_one_iff, MonoidHom.mem_ker, powMonoidHom_apply, pow_mul]
  simp

/-- In a finite cyclic group the d-th powers are exactly the elements
killed by |H|/d, for every divisor d of |H|. -/
theorem power_range {H : Type*} [CommGroup H] [Finite H] [IsCyclic H]
    (hd : d ∣ Nat.card H) :
    (powMonoidHom d : H →* H).range =
    (powMonoidHom (Nat.card H / d) : H →* H).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hx
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul,
      Nat.mul_div_cancel' hd, pow_card_eq_one']
  · have hm : Nat.card H / d ∣ Nat.card H := ⟨d, (Nat.div_mul_cancel hd).symm⟩
    rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range,
      Nat.gcd_eq_right hm, Nat.gcd_eq_right hd]

theorem power_iff {H : Type*} [CommGroup H] [Finite H] [IsCyclic H]
    (hd : d ∣ Nat.card H) (x : H) :
    (∃ y : H, y ^ d = x) ↔ x ^ (Nat.card H / d) = 1 := by
  change x ∈ (powMonoidHom d : H →* H).range ↔ _
  rw [power_range hd, MonoidHom.mem_ker, powMonoidHom_apply]

/-- The parity of the multiplier follows from the candidate hypotheses. -/
theorem even_multiplier (hp : p % 2 = 1) (hpair : q = k*p+1)
    (h8 : q % 8 = 1 ∨ q % 8 = 7) : 2 ∣ k := by
  have he : (q-1) % 2 = 0 := by omega
  rw [hpair, Nat.add_sub_cancel, Nat.mul_mod, hp, Nat.mul_one, Nat.mod_mod] at he
  exact Nat.dvd_of_mod_eq_zero he

theorem pair_size (hpair : q = k*p+1) (hk : 2 ∣ k) :
    q - 1 = 2*p*(k/2) := by
  rw [hpair, Nat.add_sub_cancel, Nat.mul_right_comm 2 p, Nat.mul_div_cancel' hk]

variable [Fact q.Prime]

instance cyclic (p q : ℕ) [Fact q.Prime] : IsCyclic (G p q) :=
  isCyclic_of_surjective
    (QuotientGroup.mk' (powMonoidHom (2*p) : (ZMod q)ˣ →* (ZMod q)ˣ).ker)
    (QuotientGroup.mk'_surjective _)

/-- Both expressions for the order in the power residue paper. -/
theorem class_order (p : ℕ) (u : (ZMod q)ˣ) :
    orderOf (u : G p q) = orderOf (u ^ (2*p)) :=
  orderOf_eq_orderOf_iff.mpr (class_pow_eq_one p u)

theorem class_order_gcd (p : ℕ) (u : (ZMod q)ˣ) :
    orderOf (u : G p q) = orderOf u / (orderOf u).gcd (2*p) := by
  rw [class_order, orderOf_pow]

theorem group_card (h : 2*p ∣ q-1) :
    Nat.card (G p q) = (q-1)/(2*p) := by
  rw [← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_ker,
    Nat.card_eq_fintype_card, ZMod.card_units, Nat.gcd_eq_right h]

/-- Every class contains exactly 2p units, including the identity class. -/
theorem fibre_card (h : 2*p ∣ q-1) (c : G p q) :
    Nat.card {u : (ZMod q)ˣ // (u : G p q) = c} = 2*p := by
  let K := (powMonoidHom (2*p) : (ZMod q)ˣ →* (ZMod q)ˣ).ker
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K c
  have e : {u : (ZMod q)ˣ // (u : G p q) = (v : G p q)} ≃ K :=
    (Equiv.mulRight v⁻¹).subtypeEquiv fun u => by
      change (u : G p q) = (v : G p q) ↔ u * v⁻¹ ∈ K
      rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  exact (Nat.card_congr e).trans (by
    unfold K
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units,
      Nat.gcd_eq_right h])

theorem candidate_card (hp : p % 2 = 1) (hpair : q = k*p+1)
    (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    Nat.card (G p q) = k/2 ∧
    ∀ c : G p q, Nat.card {u : (ZMod q)ˣ // (u : G p q) = c} = 2*p := by
  have he := pair_size hpair (even_multiplier hp hpair h8)
  have h : 2*p ∣ q-1 := ⟨_, he⟩
  refine ⟨?_, fibre_card h⟩
  rw [group_card h, he, Nat.mul_div_cancel_left _ (show 0 < 2*p by omega)]

#print axioms class_eq_iff
#print axioms class_pow_eq_one
#print axioms neg_one_class
#print axioms power_range
#print axioms power_iff
#print axioms even_multiplier
#print axioms pair_size
#print axioms cyclic
#print axioms class_order
#print axioms class_order_gcd
#print axioms group_card
#print axioms fibre_card
#print axioms candidate_card

end Zhou.Candidates
