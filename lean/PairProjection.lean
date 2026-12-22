import LocalProducts

/-!
# Projection from aggregate queries to bits

At each coordinate a bit selects a finite law on the local states.
The local laws in the pairing construction have equal first moments.
Consequently a variable in a nonconstant local average costs at least
two input factors. No bound on the coefficients of the tests is needed.
-/

namespace Zhou

open Finset

variable {I J : Type}

/-- A bit records a miss when true. -/
def bit (i : I) (b : I → Bool) : ℝ := if b i then 1 else 0

theorem affine_bit (i : I) (f : Bool → ℝ) : Degree bit 1 (fun b => f (b i)) := by
  have h := Degree.add (Degree.const (d := 1) (x := bit (I := I)) (f false))
    (Degree.scale (f true - f false) (Degree.input bit i))
  have he : (fun b : I → Bool => f false + (f true - f false) * bit i b) =
      (fun b => f (b i)) := by
    funext b
    cases hb : b i <;> simp [bit, hb]
  rw [← he]
  exact h

namespace Law

variable {Ω : Type} [Fintype Ω] {y : J → Ω → ℝ}
variable {u v : Law Ω} {d : ℕ} {f : Ω → ℝ}

theorem agree_linear (h : ∀ j, u.avg (y j) = v.avg (y j))
    (hf : Degree y d f) (hd : d ≤ 1) : u.avg f = v.avg f := by
  induction hf with
  | const a => simp
  | add _ _ ih jh => rw [avg_add, avg_add, ih hd, jh hd]
  | @step d g j hg ih =>
    have hz : ∃ a, g = fun _ => a := by
      have hzero : d = 0 := by omega
      clear ih hd
      induction hg with
      | const a => exact ⟨a, rfl⟩
      | add _ _ ih jh =>
        obtain ⟨a, rfl⟩ := ih hzero
        obtain ⟨b, rfl⟩ := jh hzero
        exact ⟨a+b, rfl⟩
      | step _ _ _ => omega
    obtain ⟨a, rfl⟩ := hz
    simp only [mul_comm _ a, avg_scale, h]

variable {A : I → Type} [∀ i, Fintype (A i)]

/-- In a degree-k local factor an arbitrary bit dependence costs one Boolean
degree. If the two laws agree on each input, degrees zero and one cost zero. -/
private theorem local_projection (y : ∀ i, J → A i → ℝ) (w : ∀ i, Bool → Law (A i))
    (i : I) (k : ℕ) (g : A i → ℝ) (hg : Degree (y i) k g)
    (a : ℕ) (ha : a = 1 ∨ (a = 2 ∧ ∀ j, (w i false).avg (y i j) = (w i true).avg (y i j))) :
    Degree bit (k/a) (fun b => (w i (b i)).avg g) := by
  by_cases h : a ≤ k
  · have hp : 0 < a := by rcases ha with he|⟨he,_⟩ <;> omega
    exact (affine_bit i (fun z => (w i z).avg g)).mono
      ((Nat.le_div_iff_mul_le hp).mpr (by simpa))
  have he : (w i false).avg g = (w i true).avg g := by
    rcases ha with rfl|⟨rfl, he⟩
    · have hzero : k = 0 := by omega
      have hz : ∃ c, g = fun _ => c := by
        clear h
        induction hg with
        | const c => exact ⟨c, rfl⟩
        | add _ _ ih jh =>
          obtain ⟨c, rfl⟩ := ih hzero
          obtain ⟨d, rfl⟩ := jh hzero
          exact ⟨c+d, rfl⟩
        | step _ _ _ => omega
      obtain ⟨c,rfl⟩ := hz
      simp
    · exact agree_linear he hg (by omega)
  have eq : (fun b : I → Bool => (w i (b i)).avg g) =
      (fun _ => (w i true).avg g) := by
    funext b
    cases b i
    · exact he
    · rfl
  rw [eq]
  exact Degree.const _

variable [Fintype I] [DecidableEq I]

theorem project (y : ∀ i, J → A i → ℝ) (w : ∀ i, Bool → Law (A i))
    (a : ℕ) (ha : a = 1 ∨ (a = 2 ∧ ∀ i j, (w i false).avg (y i j) = (w i true).avg (y i j)))
    (offset : J → ℝ) {P : (∀ i, A i) → ℝ} (hp : Degree (aggregate y offset) d P) :
    Degree bit (d/a) (fun b => (independent (fun i => w i (b i))).avg P) := by
  have hs := Separated.expand hp
  clear hp
  induction hs with
  | add _ _ ih jh =>
    simp only [avg_add]
    exact Degree.add ih jh
  | term c k g cost localDeg =>
    simp only [avg_scale, avg_independent]
    apply Degree.scale
    have hb : ∑ i, k i / a ≤ d / a := by
      have hpos : 0 < a := by rcases ha with he|⟨he,_⟩ <;> omega
      rw [Nat.le_div_iff_mul_le hpos, sum_mul]
      exact (sum_le_sum fun i _ => Nat.div_mul_le_self (k i) a).trans cost
    refine Degree.mono ?_ hb
    apply Degree.prod
    intro i _
    apply local_projection y w i (k i) (g i) (localDeg i) a
    rcases ha with he|⟨he,h⟩
    · exact Or.inl he
    · exact Or.inr ⟨he,h i⟩

/-- The same conclusion holds after a further independent average over
the outside coordinates. The polynomial and its constant offsets may
depend on that outside state. -/
theorem project_error (y : ∀ i, J → A i → ℝ) (w : ∀ i, Bool → Law (A i))
    (a : ℕ) (ha : a = 1 ∨ (a = 2 ∧ ∀ i j, (w i false).avg (y i j) = (w i true).avg (y i j)))
    (offset : Ω → J → ℝ) (outside : Law Ω) (P : Ω → (∀ i, A i) → ℝ)
    (hp : ∀ u, Degree (aggregate y (offset u)) d (P u))
    (F : (I → Bool) → ℝ) (E : ℝ)
    (hE : ∀ b x, 0 < (independent (fun i => w i (b i))).mass x →
      |outside.avg (fun u => P u x) - F b| ≤ E) :
    ∃ Q, Degree bit (d/a) Q ∧ ∀ b, |Q b - F b| ≤ E := by
  let W := fun b : I → Bool => independent (fun i => w i (b i))
  refine ⟨fun b => outside.avg (fun u => (W b).avg (P u)), ?_, ?_⟩
  · unfold avg
    apply Degree.sum
    intro u _
    apply Degree.scale
    exact project y w a ha (offset u) (hp u)
  · intro b
    have eq : outside.avg (fun u => (W b).avg (P u)) =
        (W b).avg (fun x => outside.avg (fun u => P u x)) := by
      simp only [avg, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => mul_left_comm _ _ _
    change |outside.avg (fun u => (W b).avg (P u)) - F b| ≤ E
    rw [eq]
    exact (W b).error _ _ _ (hE b)

end Law

#print axioms Law.project
#print axioms Law.project_error

end Zhou
