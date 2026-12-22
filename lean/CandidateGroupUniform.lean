import CandidateGroupRecords

/-!
# Uniform classes after conditioning independent residues on compatibility

At each coordinate choose a unit. The map from a vector of units to
its shifted classes has a constant number of preimages, so every event
in the allowed product has the same probability under the two laws.
This concerns the independent residue model, before any estimate for
integers in a short interval.
-/

namespace Zhou.Candidates

private theorem preimage_card {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (n : ℕ) (hf : ∀ b, Nat.card {a // f a = b} = n) (P : B → Prop) :
    Nat.card {a // P (f a)} = Nat.card {b // P b} * n := by
  letI := Fintype.ofFinite {b // P b}
  let e : {a // P (f a)} ≃ Σ b : {b // P b}, {a // f a = b.val} :=
    { toFun := fun a => ⟨⟨f a.val, a.property⟩, ⟨a.val, rfl⟩⟩
      invFun := fun y => ⟨y.2.val, y.2.property.symm ▸ y.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
        change f a = b at ha
        subst b
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {I : Type*} [Fintype I] (p q : I → ℕ) [∀ i, Fact (q i).Prime]
    (z : ℕ) (h8 : ∀ i, q i % 8 = 1 ∨ q i % 8 = 7)
    (T : ∀ i, Set (ZMod (q i))ˣ)

/-- The vector c_v as a function of independent unit residues. -/
noncomputable def classVector (v : ∀ i, (ZMod (q i))ˣ) (i : I) : G (p i) (q i) :=
  shifted (p i) (h8 i) (v i)

def compatibleVector (v : ∀ i, (ZMod (q i))ˣ) : Prop :=
  ∀ i, preserves (p i) z (h8 i) (T i) (v i)

def allowedVector (c : ∀ i, G (p i) (q i)) : Prop :=
  ∀ i, allowed z (target (p i) (h8 i))
    ((fun t : (ZMod (q i))ˣ => (t : G (p i) (q i))) '' T i) (c i)

theorem vector_fibre_card (h : ∀ i, 2*p i ∣ q i-1) (c : ∀ i, G (p i) (q i)) :
    Nat.card {v // classVector p q h8 v = c} = ∏ i, 2*p i := by
  let e : {v // classVector p q h8 v = c} ≃
      (∀ i, {u : (ZMod (q i))ˣ // shifted (p i) (h8 i) u = c i}) :=
    { toFun := fun v i => ⟨v.val i, congrFun v.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, funext fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => shifted_fibre_card (h i) (h8 i) (c i)

theorem allowed_vector_card :
    Nat.card {c // allowedVector p q z h8 T c} =
    ∏ i, Nat.card {x // allowed z (target (p i) (h8 i))
      ((fun t : (ZMod (q i))ˣ => (t : G (p i) (q i))) '' T i) x} := by
  let e : {c // allowedVector p q z h8 T c} ≃
      (∀ i, {x // allowed z (target (p i) (h8 i))
        ((fun t : (ZMod (q i))ˣ => (t : G (p i) (q i))) '' T i) x}) :=
    { toFun := fun c i => ⟨c.val i, c.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]

theorem record_event_card (h : ∀ i, 2*p i ∣ q i-1) (E : (∀ i, G (p i) (q i)) → Prop) :
    Nat.card {v // compatibleVector p q z h8 T v ∧ E (classVector p q h8 v)} =
    Nat.card {c // allowedVector p q z h8 T c ∧ E c} * ∏ i, 2*p i := by
  have he (v : ∀ i, (ZMod (q i))ˣ) :
      compatibleVector p q z h8 T v ↔ allowedVector p q z h8 T (classVector p q h8 v) :=
    forall_congr' fun i => allowed_iff (p i) z (h8 i) (T i) (v i)
  simp_rw [he]
  exact preimage_card _ _ (vector_fibre_card p q h8 h) (fun c => allowedVector p q z h8 T c ∧ E c)

/-- Every record can be retained by using the identity multiplier at
every prime, so conditioning has a positive denominator. -/
theorem compatible_positive : 0 < Nat.card {v // compatibleVector p q z h8 T v} := by
  have hn : Nonempty {v // compatibleVector p q z h8 T v} := by
    refine ⟨⟨fun _ => 1, fun i => ?_⟩⟩
    exact (allowed_iff (p i) z (h8 i) (T i) 1).mpr (by
      rw [shifted, QuotientGroup.mk_one, div_one]
      exact initial_allowed _ _ _)
  exact Nat.card_pos

/-- The conditional law is uniform on the Cartesian product of the
allowed sets. The event may depend on all coordinates. -/
theorem conditional_uniform (h : ∀ i, 2*p i ∣ q i-1) (E : (∀ i, G (p i) (q i)) → Prop) :
    (Nat.card {v // compatibleVector p q z h8 T v ∧ E (classVector p q h8 v)} : ℚ) /
      Nat.card {v // compatibleVector p q z h8 T v} =
    (Nat.card {c // allowedVector p q z h8 T c ∧ E c} : ℚ) /
      Nat.card {c // allowedVector p q z h8 T c} := by
  have hc : Nat.card {v // compatibleVector p q z h8 T v} =
      Nat.card {c // allowedVector p q z h8 T c} * ∏ i, 2*p i := by
    simpa only [and_true] using record_event_card p q z h8 T h (fun _ => True)
  have hp : (∏ i, 2*p i) ≠ 0 := by
    have hpos := compatible_positive p q z h8 T
    rw [hc] at hpos
    exact (Nat.pos_of_mul_pos_left hpos).ne'
  rw [record_event_card p q z h8 T h E, hc, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hp)]

#print axioms vector_fibre_card
#print axioms allowed_vector_card
#print axioms record_event_card
#print axioms compatible_positive
#print axioms conditional_uniform

end Zhou.Candidates
