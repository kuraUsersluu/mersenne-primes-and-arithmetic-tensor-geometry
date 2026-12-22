import OrderModel
import Mathlib.Tactic.FieldSimp

/-!
# From two cutoffs to the conditional law

Use I for the prime coordinates between the two order cutoffs. The first
vector is retained throughout. The second is observed with I set to zero.
In the number-theoretic application the two vectors are the valuations of
q−1 and of the order, respectively. For a fixed test, keep the finite
arithmetic sample. In the model, group the retained data by each atom
of the arithmetic support, with one further group for its complement.
Refine by the truth values of the events before and after erasure and
of the clean event, then give one representative the mass of each cell.
Any test on the retained data still satisfies the same comparison bound.
On the complement its mass lies between the values for the tests made
constant false and constant true there. These give the two required
bounds since the complement has zero arithmetic mass. The analytic
comparison and this passage to a finite space are inputs to the proof.
-/
namespace Zhou.Orders
open Finset

def eraseOn (I : Finset ℕ) (b : Vector) : Vector :=
  fun i => if i ∈ I then 0 else b i

def clean (I : Finset ℕ) (a : Vector) : Prop := ∀ i ∈ I, a i = 0

theorem erase_le (I : Finset ℕ) (b : Vector) : eraseOn I b ≤ b := by
  intro i
  simp only [eraseOn]
  split <;> omega

theorem erase_clean {I : Finset ℕ} {a b : Vector} (hab : b ≤ a)
    (ha : clean I a) : eraseOn I b = b := by
  funext i
  by_cases h : i ∈ I
  · have hbi : b i ≤ a i := hab i
    have hai := ha i h
    simp only [eraseOn, if_pos h]
    omega
  · simp [eraseOn, h]

variable {Ω Ω' : Type} {X : Finset Ω} {Y : Finset Ω'}
    {w : Ω → ℝ} {v : Ω' → ℝ} {A B : Ω → Vector} {A' B' : Ω' → Vector}
    {I : Finset ℕ} {D : Vector → Prop} {ε : ℝ}

private theorem bounds (hw : ∀ x ∈ X, 0 ≤ w x)
    (hab : ∀ x ∈ X, B x ≤ A x) (hd : Decreasing D)
    (I : Finset ℕ) (E : Vector → Vector → Prop) :
    mass X w (fun x => clean I (A x) ∧ D (eraseOn I (B x)) ∧ E (A x) (eraseOn I (B x))) ≤
      mass X w (fun x => D (B x) ∧ E (A x) (B x)) ∧
    mass X w (fun x => D (B x) ∧ E (A x) (B x)) ≤
      mass X w (fun x => D (eraseOn I (B x)) ∧ (clean I (A x) → E (A x) (eraseOn I (B x)))) := by
  constructor
  · apply mass_mono hw
    intro x hx h
    rw [erase_clean (hab x hx) h.1] at h
    exact h.2
  · apply mass_mono hw
    intro x hx h
    exact ⟨hd (erase_le I (B x)) h.1, fun hg => by rw [erase_clean (hab x hx) hg]; exact h.2⟩

private theorem width (X : Finset Ω) (w : Ω → ℝ) (A B : Ω → Vector)
    (I : Finset ℕ) (D : Vector → Prop) (E : Vector → Vector → Prop) :
    mass X w (fun x => D (eraseOn I (B x)) ∧ (clean I (A x) → E (A x) (eraseOn I (B x)))) =
      mass X w (fun x => clean I (A x) ∧ D (eraseOn I (B x)) ∧ E (A x) (eraseOn I (B x))) +
      mass X w (fun x => D (eraseOn I (B x)) ∧ ¬clean I (A x)) := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases ha : clean I (A x) <;> simp [onEvent, ha]

/-- A uniform bound for each event intersected with a decreasing condition.
Only the model pays the error from the extra primes. -/
theorem transfer (hw : ∀ x ∈ X, 0 ≤ w x) (hv : ∀ y ∈ Y, 0 ≤ v y)
    (hab : ∀ x ∈ X, B x ≤ A x) (hab' : ∀ y ∈ Y, B' y ≤ A' y)
    (hd : Decreasing D) (h : ∀ F : Vector → Vector → Prop,
      |mass X w (fun x => F (A x) (eraseOn I (B x))) -
        mass Y v (fun y => F (A' y) (eraseOn I (B' y)))| ≤ ε)
    (E : Vector → Vector → Prop) :
    |mass X w (fun x => D (B x) ∧ E (A x) (B x)) -
      mass Y v (fun y => D (B' y) ∧ E (A' y) (B' y))| ≤
    ε + mass Y v (fun y => D (eraseOn I (B' y)) ∧ ¬clean I (A' y)) := by
  obtain ⟨hxl,hxu⟩ := bounds hw hab hd I E
  obtain ⟨hyl,hyu⟩ := bounds hv hab' hd I E
  have hl := (abs_le.mp (h (fun a b => clean I a ∧ D b ∧ E a b))).1
  have hu := (abs_le.mp (h (fun a b => D b ∧ (clean I a → E a b)))).2
  have he := width Y v A' B' I D E
  apply abs_le.mpr
  constructor
  · linarith only [hl, hxl, hyu, he]
  · linarith only [hu, hxu, hyl, he]

/-- The comparison applies to the conditioning event itself. -/
theorem marginal (hw : ∀ x ∈ X, 0 ≤ w x) (hv : ∀ y ∈ Y, 0 ≤ v y)
    (hab : ∀ x ∈ X, B x ≤ A x) (hab' : ∀ y ∈ Y, B' y ≤ A' y)
    (hd : Decreasing D) (h : ∀ F : Vector → Vector → Prop,
      |mass X w (fun x => F (A x) (eraseOn I (B x))) -
        mass Y v (fun y => F (A' y) (eraseOn I (B' y)))| ≤ ε) :
    |mass X w (fun x => D (B x)) - mass Y v (fun y => D (B' y))| ≤
    ε + mass Y v (fun y => D (eraseOn I (B' y)) ∧ ¬clean I (A' y)) := by
  simpa only [and_true] using transfer hw hv hab hab' hd h (fun _ _ => True)

/-- Divide by the model mass. Here x and y are the two masses of an
intersection, while s and t are the masses of the conditioning event. -/
theorem normalized {x y s t e : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s)
    (ht : 0 < t) (he : e < t) (hxy : |x-y| ≤ e) (hst : |s-t| ≤ e) :
    0 < s ∧ |x / s - y / t| ≤ 2 * e / t := by
  have hs : 0 < s := by linarith [(abs_le.mp hst).1]
  have hf : |x / s| ≤ 1 := (abs_of_nonneg (div_nonneg hx hs.le)).le.trans
    ((div_le_one hs).mpr hxs)
  have hm : |(x/s)*(t-s)| ≤ e := by
    rw [abs_mul, abs_sub_comm t]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans hst
  refine ⟨hs, ?_⟩
  have id : (x / s - y / t) * t = (x/s)*(t-s)+(x-y) := by
    field_simp
    ring
  rw [le_div_iff₀ ht]
  calc
    _ = |(x / s - y / t) * t| := by rw [abs_mul, abs_of_pos ht]
    _ ≤ 2 * e := by rw [id]; exact (abs_add_le _ _).trans ((add_le_add hm hxy).trans (by linarith))

theorem conditional (hw : ∀ x ∈ X, 0 ≤ w x) (hv : ∀ y ∈ Y, 0 ≤ v y)
    (hab : ∀ x ∈ X, B x ≤ A x) (hab' : ∀ y ∈ Y, B' y ≤ A' y)
    (hd : Decreasing D) (h : ∀ F : Vector → Vector → Prop,
      |mass X w (fun x => F (A x) (eraseOn I (B x))) -
        mass Y v (fun y => F (A' y) (eraseOn I (B' y)))| ≤ ε)
    (he : ε + mass Y v (fun y => D (eraseOn I (B' y)) ∧ ¬clean I (A' y)) <
        mass Y v (fun y => D (B' y)))
    (E : Vector → Vector → Prop) :
    0 < mass X w (fun x => D (B x)) ∧
      |mass X w (fun x => D (B x) ∧ E (A x) (B x)) / mass X w (fun x => D (B x)) -
       mass Y v (fun y => D (B' y) ∧ E (A' y) (B' y)) / mass Y v (fun y => D (B' y))| ≤
      2 * (ε + mass Y v (fun y => D (eraseOn I (B' y)) ∧ ¬clean I (A' y))) /
        mass Y v (fun y => D (B' y)) := by
  have hm := marginal hw hv hab hab' hd h
  have ht := lt_of_le_of_lt ((abs_nonneg _).trans hm) he
  exact normalized (mass_nonneg hw _) (mass_mono hw (fun _ _ h => h.1)) ht he
    (transfer hw hv hab hab' hd h E) hm

#print axioms erase_le
#print axioms erase_clean
#print axioms transfer
#print axioms marginal
#print axioms normalized
#print axioms conditional
end Zhou.Orders
