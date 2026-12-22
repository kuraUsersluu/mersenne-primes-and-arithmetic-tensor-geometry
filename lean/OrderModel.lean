import OrderComparison
import Mathlib.Tactic.Ring

/-!
# The cost of deleting coordinates

In the last section of the paper, take I to be the primes strictly above ℓ.
The sample space here is finite. For fixed z group the model by Z,
membership of B in D and min(A,2) on I. Choose one representative per
nonempty cell, keeping its B. On I replace every A ≥ 2 by a common
integer at least 2 and at least every selected B on I. This preserves
B ≤ A, all tested events and the two independence assumptions, since
the new A on I depends only on min(A,2) on I. Give each representative
its cell probability. The finite proof uses only the two factorizations
stated below.
-/
namespace Zhou.Orders
open Finset

variable {Ω : Type} {X : Finset Ω} {w : Ω → ℝ}

theorem mass_nonneg (hw : ∀ x ∈ X, 0 ≤ w x) (P : Ω → Prop) : 0 ≤ mass X w P := by
  unfold mass
  apply sum_nonneg
  intro x hx
  unfold onEvent
  split
  · exact hw x hx
  · exact le_rfl

theorem mass_mono (hw : ∀ x ∈ X, 0 ≤ w x) {P Q : Ω → Prop}
    (h : ∀ x ∈ X, P x → Q x) : mass X w P ≤ mass X w Q := by
  unfold mass
  apply sum_le_sum
  intro x hx
  by_cases hp : P x
  · simp [onEvent, hp, h x hx hp]
  · simp only [onEvent, if_neg hp]
    split
    · exact hw x hx
    · exact le_rfl

def bits (I : Finset ℕ) (a : Vector) : Vector :=
  fun i => if i ∈ I then bit (a i) else 0

/-- Independence of the event of a repeated prime from the other bits. -/
def independentRepeat (X : Finset Ω) (w : Ω → ℝ) (I : Finset ℕ)
    (A : Ω → Vector) (i : ℕ) : Prop :=
  ∀ P : Vector → Prop,
    mass X w (fun x => 2 ≤ A x i ∧ P (bits (I.erase i) (A x))) =
    mass X w (fun x => 2 ≤ A x i) *
      mass X w (fun x => P (bits (I.erase i) (A x)))

theorem repeat_under_condition (hw : ∀ x ∈ X, 0 ≤ w x)
    {I : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    {D : Vector → Prop} (hd : Decreasing D) {A : Ω → Vector}
    (hind : independentRepeat X w I A i) :
    mass X w (fun x => 2 ≤ A x i ∧ D (bits I (A x))) ≤
    mass X w (fun x => 2 ≤ A x i) * mass X w (fun x => D (bits I (A x))) := by
  let P := fun u : Vector => D (fun j => if j = i then 1 else u j)
  have force (x : Ω) (h : 2 ≤ A x i) : D (bits I (A x)) → P (bits (I.erase i) (A x)) := by
    intro hx
    apply hd _ hx
    intro j
    by_cases he : j = i
    · subst j
      simp [bits, hi, bit, show 0 < A x i by omega]
    · simp [bits, he]
  have forget (x : Ω) : P (bits (I.erase i) (A x)) → D (bits I (A x)) := by
    intro hx
    apply hd _ hx
    intro j
    by_cases he : j = i
    · subst j
      simp [bits, hi, bit]
      split <;> omega
    · simp [bits, he]
  refine le_trans (b := mass X w (fun x => 2 ≤ A x i ∧ P (bits (I.erase i) (A x))))
    (mass_mono hw (fun x _ h => ⟨h.1, force x h.1 h.2⟩)) ?_
  rw [hind P]
  exact mul_le_mul_of_nonneg_left (mass_mono hw (fun x _ => forget x)) (mass_nonneg hw _)

/-- Union bound retaining the common event C on both sides. -/
theorem delete_repeats (hw : ∀ x ∈ X, 0 ≤ w x) (I : Finset ℕ)
    (A : Ω → Vector) (C : Ω → Prop) :
    mass X w C ≤ mass X w (fun x => C x ∧ ∀ i ∈ I, A x i < 2) +
      ∑ i ∈ I, mass X w (fun x => 2 ≤ A x i ∧ C x) := by
  classical
  unfold mass
  rw [sum_comm (s := I), ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  let c := fun i => onEvent (2 ≤ A x i ∧ C x) (w x)
  have hzero : ∀ i ∈ I, 0 ≤ c i := by
    intro i _
    unfold c onEvent
    split
    · exact hw x hx
    · exact le_rfl
  by_cases h : C x
  · by_cases hall : ∀ i ∈ I, A x i < 2
    · have hh := sum_nonneg hzero
      simp only [onEvent, if_pos h, if_pos (And.intro h hall)]
      exact le_add_of_nonneg_right hh
    · push Not at hall
      obtain ⟨i, hi, ha⟩ := hall
      have he : c i = w x := by simp [c, onEvent, ha, h]
      have hn : ¬(C x ∧ ∀ i ∈ I, A x i < 2) := fun hk => Nat.not_lt.mpr ha (hk.2 i hi)
      simp only [onEvent, if_pos h, if_neg hn, zero_add]
      exact he.ge.trans (single_le_sum hzero hi)
  · have hn : ¬(C x ∧ ∀ i ∈ I, A x i < 2) := fun hk => h hk.1
    simp only [onEvent, if_neg h, if_neg hn, zero_add]
    exact sum_nonneg hzero

/-- The finite form of the coordinate deletion estimate before estimating the Euler products.
Z is the event that every omitted order exponent vanishes. -/
theorem erasure (hw : ∀ x ∈ X, 0 ≤ w x) (I : Finset ℕ)
    (A B : Ω → Vector) (hab : ∀ x ∈ X, B x ≤ A x)
    (D : Vector → Prop) (hd : Decreasing D)
    (hind : ∀ i ∈ I, independentRepeat X w I A i)
    (Z : Ω → Prop) (hz : ∀ x ∈ X, Z x → ∀ i ∉ I, B x i = 0)
    (hsep : ∀ P : Vector → Prop,
      mass X w (fun x => Z x ∧ P (fun i => if i ∈ I then A x i else 0)) =
      mass X w Z * mass X w (fun x => P (fun i => if i ∈ I then A x i else 0))) :
    mass X w Z * ((1 - ∑ i ∈ I, mass X w (fun x => 2 ≤ A x i)) *
      mass X w (fun x => D (bits I (A x)))) ≤ mass X w (fun x => D (B x)) := by
  let C := fun x => D (bits I (A x))
  let G := fun x => C x ∧ ∀ i ∈ I, A x i < 2
  have h1 : (1 - ∑ i ∈ I, mass X w (fun x => 2 ≤ A x i)) * mass X w C ≤ mass X w G := by
    rw [sub_mul, one_mul, sum_mul, sub_le_iff_le_add]
    apply (delete_repeats hw I A C).trans
    exact add_le_add le_rfl (sum_le_sum (fun i hi =>
      repeat_under_condition hw hi hd (hind i hi)))
  have h2 : mass X w (fun x => Z x ∧ G x) = mass X w Z * mass X w G := by
    let P := fun v : Vector => D (bits I v) ∧ ∀ i ∈ I, v i < 2
    have hP : (fun x => P (fun i => if i ∈ I then A x i else 0)) = G := by
      funext x
      have hb : bits I (fun i => if i ∈ I then A x i else 0) = bits I (A x) := by
        funext i
        by_cases hi : i ∈ I <;> simp [bits, hi]
      simp only [P, hb, G, C]
      apply propext
      exact and_congr_right fun _ => ⟨fun h i hi => by simpa [hi] using h i hi,
        fun h i hi => by simpa [hi] using h i hi⟩
    have e := hsep P
    change mass X w (fun x => Z x ∧ (fun y => P (fun i => if i ∈ I then A y i else 0)) x) =
      mass X w Z * mass X w (fun x => P (fun i => if i ∈ I then A x i else 0)) at e
    rw [hP] at e
    exact e
  refine (mul_le_mul_of_nonneg_left h1 (mass_nonneg hw Z)).trans ?_
  rw [← h2]
  apply mass_mono hw
  intro x hx h
  apply hd _ h.2.1
  intro i
  have ha : B x i ≤ A x i := hab x hx i
  by_cases hi : i ∈ I
  · have hb : A x i < 2 := h.2.2 i hi
    simp only [bits, if_pos hi, bit]
    split <;> omega
  · simp [bits, hi, hz x hx h.1 i hi]

#print axioms mass_nonneg
#print axioms mass_mono
#print axioms repeat_under_condition
#print axioms delete_repeats
#print axioms erasure
end Zhou.Orders
