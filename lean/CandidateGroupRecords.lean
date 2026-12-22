import CandidateGroupTests
import CandidateGroupCharacters

/-!
# The allowed classes at a single candidate

T is the set of units tested in the second record. For the first record
it is empty. We work with actual congruences in ZMod q for each test and
with all complex characters through order z, including the principal one
when z is positive.
-/

namespace Zhou.Candidates

open scoped Classical

variable {p q : ℕ} [Fact q.Prime]

/-- The recorded conditions on a single multiplier. -/
def preserves (p z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (T : Set (ZMod q)ˣ) (v : (ZMod q)ˣ) : Prop :=
  (∀ χ : G p q →* ℂˣ, orderOf χ ≤ z → χ (shifted p h8 v) = χ (target p h8)) ∧
    ∀ t ∈ T, (2 * ((v : ZMod q) * (t : ZMod q))^2)^p = 1 ↔
      (2 * (t : ZMod q)^2)^p = 1

/-- The right hand side of the formula for the second record.
U is the image of the tested labels in the quotient. -/
def allowed (z : ℕ) (c₀ : G p q) (U : Set (G p q)) (c : G p q) : Prop :=
  (∃ y : G p q, c = c₀ * y ^ recordLcm (Nat.card (G p q)) z) ∧
    if c₀ ∈ U then c = c₀ else c ∉ U

private theorem table_iff {H A : Type*} (f : A → H) (T : Set A) (c c₀ : H) :
    (∀ t ∈ T, f t = c ↔ f t = c₀) ↔
    if c₀ ∈ f '' T then c = c₀ else c ∉ f '' T := by
  by_cases h : c₀ ∈ f '' T
  · rw [if_pos h]
    obtain ⟨t, ht, he⟩ := h
    exact ⟨fun h' => ((h' t ht).mpr he).symm.trans he, fun e _ _ => by rw [e]⟩
  · rw [if_neg h]
    constructor
    · rintro h' ⟨t, ht, he⟩
      exact h ⟨t, ht, (h' t ht).mp he⟩
    · exact fun h' t ht => iff_of_false (fun he => h' ⟨t, ht, he⟩) (fun he => h ⟨t, ht, he⟩)

/-- This computes the allowed set from the character values and the
individual hits and misses. Repeated labels cause no change. -/
theorem allowed_iff (p z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (T : Set (ZMod q)ˣ) (v : (ZMod q)ˣ) :
    preserves p z h8 T v ↔
      allowed z (target p h8) ((fun t : (ZMod q)ˣ => (t : G p q)) '' T) (shifted p h8 v) := by
  refine and_congr (character_record z (shifted p h8 v) (target p h8)) ?_
  refine Iff.trans ?_ (table_iff (fun t : (ZMod q)ˣ => (t : G p q)) T
    (shifted p h8 v) (target p h8))
  exact forall_congr' fun t => forall_congr' fun _ =>
    iff_congr (shifted_iff p h8 v t).symm (target_iff p h8 t).symm

/-- With no table, agreement on the characters gives exactly one coset. -/
theorem first_record (p z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (v : (ZMod q)ˣ) :
    preserves p z h8 ∅ v ↔
    ∃ y : G p q, shifted p h8 v = target p h8 * y ^ recordLcm (Nat.card (G p q)) z := by
  simpa [preserves] using character_record z (shifted p h8 v) (target p h8)

omit [Fact q.Prime] in
theorem initial_allowed (z : ℕ) (c₀ : G p q) (U : Set (G p q)) :
    allowed z c₀ U c₀ := by
  refine ⟨⟨1, by rw [one_pow, mul_one]⟩, ?_⟩
  split
  · rfl
  · assumption

/-- Each allowed class gives exactly 2p possible residues for v.
The residue zero is absent since the domain is the unit group. -/
theorem record_fibre_card (h : 2*p ∣ q-1) (z : ℕ) (h8 : q % 8 = 1 ∨ q % 8 = 7)
    (T : Set (ZMod q)ˣ) (c : G p q) :
    Nat.card {v : (ZMod q)ˣ // shifted p h8 v = c ∧ preserves p z h8 T v} =
    if allowed z (target p h8) ((fun t : (ZMod q)ˣ => (t : G p q)) '' T) c
    then 2*p else 0 := by
  let U := (fun t : (ZMod q)ˣ => (t : G p q)) '' T
  have he (v : (ZMod q)ˣ) :
      (shifted p h8 v = c ∧ preserves p z h8 T v) ↔
      shifted p h8 v = c ∧ allowed z (target p h8) U c := by
    apply and_congr_right
    intro hv
    rw [allowed_iff, hv]
  simp_rw [he]
  by_cases hc : allowed z (target p h8) U c
  · rw [if_pos hc]
    simp only [hc, and_true]
    exact shifted_fibre_card h h8 c
  · rw [if_neg hc]
    simp [hc]

/-- The off-diagonal table of labels r_i r_j / r_h² in the paper. -/
def offDiagonal {I : Type*} (r : I → (ZMod q)ˣ) : Set (ZMod q)ˣ :=
  {t | ∃ i j h, ¬(i = j ∧ j = h) ∧ t = r i * r j / (r h)^2}

/-- For this table the tested classes are exactly the off-diagonal
sums [r_i] + [r_j] - 2[r_h] in additive notation. -/
theorem offDiagonal_image {I : Type*} (p : ℕ) (r : I → (ZMod q)ˣ) :
    (fun t : (ZMod q)ˣ => (t : G p q)) '' offDiagonal r =
      {c : G p q | ∃ i j h, ¬(i = j ∧ j = h) ∧
        c = (r i : G p q) * (r j : G p q) / (r h : G p q)^2} := by
  ext c
  constructor
  · rintro ⟨t, ⟨i, j, h, hne, rfl⟩, rfl⟩
    exact ⟨i, j, h, hne, rfl⟩
  · rintro ⟨i, j, h, hne, rfl⟩
    exact ⟨_, ⟨i, j, h, hne, rfl⟩, rfl⟩

#print axioms allowed_iff
#print axioms first_record
#print axioms initial_allowed
#print axioms record_fibre_card
#print axioms offDiagonal_image

end Zhou.Candidates
