import CandidateGroupRecords
import CandidateGroupLabels

/-!
# Forced hits and all possible hits in the local records

The identity here is the zero class in the paper. The criteria hold
before imposing an interval restriction on representatives.
-/

namespace Zhou.Candidates

open scoped Classical

variable {p q : ℕ} [Fact q.Prime]

/-- The test is forced precisely when the target is the identity and
the table contains the identity or excludes all other classes in the
coset. The first condition is written as actual Mersenne divisibility. -/
theorem forced_hit_iff (p z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) (U : Set (G p q)) :
    {c | allowed z (target p h8) U c} = ({1} : Set (G p q)) ↔
      q ∣ 2^p-1 ∧ (1 ∈ U ∨
        ∀ y : G p q, y ^ recordLcm (Nat.card (G p q)) z ≠ 1 →
          y ^ recordLcm (Nat.card (G p q)) z ∈ U) := by
  rw [← target_divisor_iff p h8]
  constructor
  · intro h
    have ht : target p h8 ∈ {c | allowed z (target p h8) U c} := initial_allowed _ _ _
    rw [h, Set.mem_singleton_iff] at ht
    refine ⟨ht, or_iff_not_imp_left.mpr fun hu y hy => ?_⟩
    by_contra hn
    apply hy
    rw [← Set.mem_singleton_iff, ← h, ht]
    exact ⟨⟨y, (one_mul _).symm⟩, by rw [if_neg hu]; exact hn⟩
  · rintro ⟨ht, h⟩
    rw [ht]
    ext c
    rw [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, rfl⟩, hc⟩
      rw [one_mul] at hc ⊢
      split at hc
      · exact hc
      · next hu => exact of_not_not fun hn => hc (h.resolve_left hu y hn)
    · rintro rfl
      exact initial_allowed _ _ _

/-- With no table, a hit is forced precisely when the Mersenne number
is divisible by q and the lcm equals the group size. -/
theorem first_forced_iff (p z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    {c | allowed z (target p h8) ∅ c} = ({1} : Set (G p q)) ↔
      q ∣ 2^p-1 ∧ recordLcm (Nat.card (G p q)) z = Nat.card (G p q) := by
  rw [forced_hit_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G p q)
    have he : g ^ recordLcm (Nat.card (G p q)) z = 1 :=
      of_not_not fun hn => h.resolve_left (Set.notMem_empty _) g hn
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [orderOf_eq_card_of_zpowers_eq_top ((Subgroup.eq_top_iff' _).mpr hg)] at hd
    exact Nat.dvd_antisymm (recordLcm_dvd _ _) hd
  · intro h
    right
    exact fun y hn => (hn (by rw [h, pow_card_eq_one'])).elim

/-- For the first record the possibility of a hit can be checked by
a single modular exponentiation with the lcm of the character orders. -/
theorem first_possible_iff {k : ℕ} (z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hp : p % 2 = 1) (hpair : q = k*p+1) :
    allowed z (target p h8) ∅ 1 ↔
    2^((q-1)/(2*recordLcm (k/2) z)) % q = 1 := by
  have hc := (candidate_card hp hpair h8).1
  have hd := (Nat.dvd_div_iff_mul_dvd (even_multiplier hp hpair h8)).mp
    (recordLcm_dvd (k/2) z)
  rw [← target_power_iff hpair h8 hd]
  simp only [allowed, hc, Set.notMem_empty, ↓reduceIte, not_false_eq_true, and_true]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y⁻¹, ?_⟩
    rw [inv_pow, eq_comm, eq_inv_iff_mul_eq_one]
    exact hy.symm
  · rintro ⟨y, hy⟩
    exact ⟨y⁻¹, by rw [inv_pow, hy, mul_inv_cancel]⟩

omit [Fact q.Prime] in
/-- For a group without small nontrivial divisors the short characters
are all principal. If no initial table entry hits, the only excluded
classes are the tested ones. -/
theorem rough_record (z : ℕ) (c₀ : G p q) (U : Set (G p q)) (h₀ : c₀ ∉ U)
    (hr : ∀ j : ℕ, j ∣ Nat.card (G p q) → j ≤ z → j = 1) :
    {c | allowed z c₀ U c} = Uᶜ := by
  have hl : recordLcm (Nat.card (G p q)) z = 1 := by
    apply Nat.eq_one_of_dvd_one
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hz, hd⟩ := Finset.mem_filter.mp hj
    exact (hr j hd (Nat.le_of_lt_succ (Finset.mem_range.mp hz))).dvd
  ext c
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, allowed, hl, pow_one, if_neg h₀]
  exact ⟨And.right, fun hc => ⟨⟨c/c₀, (mul_div_cancel c₀ c).symm⟩, hc⟩⟩

private theorem coset_card {H : Type*} [CommGroup H] [Finite H] [IsCyclic H]
    (z : ℕ) (c₀ : H) :
    Nat.card {c // ∃ y : H, c = c₀ * y ^ recordLcm (Nat.card H) z} =
      Nat.card H / recordLcm (Nat.card H) z := by
  let d := recordLcm (Nat.card H) z
  let L := (powMonoidHom d : H →* H).range
  have e : {c // ∃ y : H, c = c₀ * y ^ d} ≃ L :=
    (Equiv.mulLeft c₀⁻¹).subtypeEquiv fun c => by
      change (∃ y : H, c = c₀ * y ^ d) ↔ c₀⁻¹ * c ∈ L
      simp only [L, MonoidHom.mem_range, powMonoidHom_apply]
      exact exists_congr fun y => by rw [eq_inv_mul_iff_mul_eq, eq_comm]
  rw [Nat.card_congr e]
  unfold L d
  rw [IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right (recordLcm_dvd _ _)]

/-- The coset in the first record has exactly m/l elements. -/
theorem first_record_card (z : ℕ) (c₀ : G p q) :
    Nat.card {c // allowed z c₀ ∅ c} =
      Nat.card (G p q) / recordLcm (Nat.card (G p q)) z := by
  simp only [allowed, Set.notMem_empty, ↓reduceIte, not_false_eq_true, and_true]
  exact coset_card z c₀

/-- The two representatives a and q-a have opposite parity and the
same image, since -1 maps to the identity. -/
theorem odd_representative (h8 : q % 8 = 1 ∨ q % 8 = 7) (c : G p q) :
    ∃ a : ℕ, a % 2 = 1 ∧ a < q ∧ ∃ ha : a.Coprime q, (ZMod.unitOfCoprime a ha : G p q) = c := by
  obtain ⟨a, ha, hlt, hu, he⟩ := class_representative c
  by_cases ho : a % 2 = 1
  · exact ⟨a, ho, hlt, hu, he⟩
  have hn : (q-a).Coprime q := by
    apply Nat.Coprime.symm
    apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    omega
  refine ⟨q-a, by omega, by omega, hn, ?_⟩
  have hs : ZMod.unitOfCoprime (q-a) hn = -1 * ZMod.unitOfCoprime a hu := by
    apply Units.ext
    simp [Nat.cast_sub hlt.le]
  rw [hs, QuotientGroup.mk_mul, neg_one_class, one_mul, he]

/-- A local class is allowed exactly when some positive odd integer
less than q realizes it and preserves the whole record. -/
theorem realized_iff (z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (T : Set (ZMod q)ˣ) (c : G p q) :
    allowed z (target p h8) ((fun t : (ZMod q)ˣ => (t : G p q)) '' T) c ↔
      ∃ a : ℕ, a % 2 = 1 ∧ a < q ∧ ∃ ha : a.Coprime q,
        preserves p z h8 T (ZMod.unitOfCoprime a ha) ∧
          shifted p h8 (ZMod.unitOfCoprime a ha) = c := by
  constructor
  · intro hc
    obtain ⟨a, ha, hlt, hu, he⟩ := odd_representative h8 (target p h8 / c)
    have hs : shifted p h8 (ZMod.unitOfCoprime a hu) = c := by
      rw [shifted, he]
      exact div_div_cancel (target p h8) c
    exact ⟨a, ha, hlt, hu, (allowed_iff p z h8 T _).mpr (hs.symm ▸ hc), hs⟩
  · rintro ⟨a, _, _, ha, ht, rfl⟩
    exact (allowed_iff p z h8 T _).mp ht

/-- The first record admits an odd integer hit precisely when its power
test succeeds. This is a local assertion at one prime q. -/
theorem first_integer_hit_iff {k : ℕ} (z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (hp : p % 2 = 1) (hpair : q = k*p+1) :
    (∃ a : ℕ, a % 2 = 1 ∧ a < q ∧ ∃ ha : a.Coprime q,
        preserves p z h8 ∅ (ZMod.unitOfCoprime a ha) ∧ q ∣ (2*a^2)^p-1) ↔
    2^((q-1)/(2*recordLcm (k/2) z)) % q = 1 := by
  have h := realized_iff z h8 ∅ (1 : G p q)
  simp only [Set.image_empty, shifted_divisor_iff] at h
  exact h.symm.trans (first_possible_iff z h8 hp hpair)

#print axioms odd_representative
#print axioms first_record_card
#print axioms realized_iff
#print axioms first_integer_hit_iff
#print axioms forced_hit_iff
#print axioms first_forced_iff
#print axioms first_possible_iff
#print axioms rough_record

end Zhou.Candidates
