import CandidateGroupUniform
import Mathlib.Algebra.BigOperators.Associated

/-!
# Exact conditioning for a full period of consecutive odd integers

The integer at position j is 2(a+j)+1, with arbitrary integer a. For
distinct odd primes q_i, the first product(q_i) positions give all
residue vectors exactly once. Restricting to the compatible positions
therefore gives the uniform distribution on the allowed product.
The article obtains an estimate on much shorter intervals.
-/

namespace Zhou.Candidates

variable {I : Type*} [Fintype I] (p q : I → ℕ) [∀ i, Fact (q i).Prime]
  (z : ℕ) (h8 : ∀ i, q i % 8 = 1 ∨ q i % 8 = 7)
  (T : ∀ i, Set (ZMod (q i))ˣ)

def oddResidues (a : ℤ) (j : Fin (∏ i, q i)) (i : I) : ZMod (q i) :=
  ((2*(a+(j.val : ℤ))+1 : ℤ) : ZMod (q i))

private theorem offset_eq (hinj : Function.Injective q) {j k : Fin (∏ i, q i)}
    (h : ∀ i, (j.val : ZMod (q i)) = (k.val : ZMod (q i))) (hle : j.val ≤ k.val) :
    j = k := by
  have he : (∏ i, q i) ∣ k.val - j.val := by
    rw (occs := .pos [1]) [← Finset.prod_image (s := Finset.univ) (f := fun x : ℕ => x) hinj.injOn]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact (Fact.out : (q i).Prime).prime
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (h i))
  have hz := Nat.eq_zero_of_dvd_of_lt he ((Nat.sub_le _ _).trans_lt k.isLt)
  exact Fin.ext (Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hz))

include h8 in
theorem odd_bijective (hinj : Function.Injective q) (a : ℤ) :
    Function.Bijective (oddResidues q a) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro j k he
    have h (i : I) : (j.val : ZMod (q i)) = (k.val : ZMod (q i)) := by
      have hu := Nat.coprime_two_left.mpr
        ((Fact.out : (q i).Prime).odd_of_ne_two (by have := h8 i; omega))
      have h2 : (2 : ZMod (q i)) ≠ 0 := by
        simpa using ((ZMod.isUnit_iff_coprime 2 (q i)).mpr hu).ne_zero
      have hh := congrFun he i
      simp only [oddResidues, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_one] at hh
      exact add_left_cancel (mul_left_cancel₀ h2 (add_right_cancel hh))
    rcases le_total j.val k.val with hj | hk
    · exact offset_eq q hinj h hj
    · exact (offset_eq q hinj (fun i => (h i).symm) hk).symm
  · rw [Nat.card_fin, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => by rw [Nat.card_eq_fintype_card, ZMod.card]

/-- Count the positions with a common odd integer giving unit residues
at all primes and satisfying P on the resulting vector. -/
noncomputable def periodCount (a : ℤ) (P : (∀ i, (ZMod (q i))ˣ) → Prop) : ℕ :=
  Nat.card {j : Fin (∏ i, q i) // ∃ u : ∀ i, (ZMod (q i))ˣ,
    P u ∧ ∀ i, (u i : ZMod (q i)) = oddResidues q a j i}

include h8 in
theorem period_count (hinj : Function.Injective q) (a : ℤ)
    (P : (∀ i, (ZMod (q i))ˣ) → Prop) :
    periodCount q a P = Nat.card {u // P u} := by
  let f : (∀ i, (ZMod (q i))ˣ) → ∀ i, ZMod (q i) := fun u i => (u i : ZMod (q i))
  have hf : Function.Injective f := by
    intro u v h
    exact funext fun i => Units.ext (congrFun h i)
  let e := Equiv.ofBijective _ (odd_bijective q h8 hinj a)
  unfold periodCount
  refine Eq.trans ?_ (Nat.card_image_of_injOn (s := {u | P u}) hf.injOn)
  apply Nat.card_congr
  refine e.subtypeEquiv fun j => ?_
  exact exists_congr fun u => and_congr_right fun _ =>
    ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem period_positive (hinj : Function.Injective q) (a : ℤ) :
    0 < periodCount q a (compatibleVector p q z h8 T) := by
  rw [period_count q h8 hinj]
  exact compatible_positive p q z h8 T

/-- Exact counts, including for events of probability zero. -/
theorem period_event (hinj : Function.Injective q) (h : ∀ i, 2*p i ∣ q i-1)
    (a : ℤ) (E : (∀ i, G (p i) (q i)) → Prop) :
    periodCount q a (fun u => compatibleVector p q z h8 T u ∧ E (classVector p q h8 u)) =
      Nat.card {c // allowedVector p q z h8 T c ∧ E c} * ∏ i, 2*p i := by
  rw [period_count q h8 hinj]
  exact record_event_card p q z h8 T h E

theorem period_uniform (hinj : Function.Injective q) (h : ∀ i, 2*p i ∣ q i-1)
    (a : ℤ) (E : (∀ i, G (p i) (q i)) → Prop) :
    (periodCount q a (fun u =>
       compatibleVector p q z h8 T u ∧ E (classVector p q h8 u)) : ℚ) /
      periodCount q a (compatibleVector p q z h8 T) =
    (Nat.card {c // allowedVector p q z h8 T c ∧ E c} : ℚ) /
      Nat.card {c // allowedVector p q z h8 T c} := by
  rw [period_count q h8 hinj, period_count q h8 hinj]
  exact conditional_uniform p q z h8 T h E

#print axioms odd_bijective
#print axioms period_count
#print axioms period_positive
#print axioms period_event
#print axioms period_uniform

end Zhou.Candidates
