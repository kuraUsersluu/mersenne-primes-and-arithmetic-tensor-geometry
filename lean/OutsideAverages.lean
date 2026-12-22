import ConditionalQueries

/-!
# Conditional averaging from marginal probabilities

In the polynomial approximation theorem, the first component of the
joint law is the assignment on the distinguished positions. The second
component is the entire outside vector. No independence is required
between its entries. The offset in each reading may include all the
known centering constants.
-/

namespace Zhou
open Finset

namespace Law

/-- Condition a finite joint law on a first component of positive mass. -/
noncomputable def given {X Ω : Type} [Fintype X] [Fintype Ω]
    (p : Law (X × Ω)) (x : X) (hx : 0 < ∑ u, p.mass (x,u)) : Law Ω where
  mass u := p.mass (x,u) / ∑ v, p.mass (x,v)
  nonneg u := div_nonneg (p.nonneg _) hx.le
  total := by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hx.ne']

private theorem zero_degree {J B : Type} {y : J → B → ℝ} {f : B → ℝ}
    {k : ℕ} (h : Degree y k f) (hk : k = 0) (a b : B) : f a = f b := by
  induction h with
  | const _ => rfl
  | add _ _ ih jh => exact congrArg₂ (· + ·) (ih hk) (jh hk)
  | step _ _ _ => omega

variable {R J : Type} [Fintype R] [DecidableEq R]
  {G : R → Type} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]

/-- The mass of one complete assignment on s, with the other positions free. -/
noncomputable def marginal (u : Law (∀ i, G i)) (s : Finset R)
    (z : ∀ i : s, G i.val) : ℝ :=
  ∑ x ∈ univ.filter (fun x : ∀ i, G i => (fun i : s => x i.val) = z), u.mass x

variable {u v : Law (∀ i, G i)}

theorem agree_on (s : Finset R) (hm : ∀ z, u.marginal s z = v.marginal s z)
    {f : (∀ i, G i) → ℝ} (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
    u.avg f = v.avg f := by
  let π := fun (x : ∀ i, G i) (i : s) => x i.val
  unfold avg
  rw [← Finset.sum_fiberwise univ π (fun x => u.mass x * f x),
      ← Finset.sum_fiberwise univ π (fun x => v.mass x * f x)]
  apply sum_congr rfl
  intro z _
  let t := univ.filter (fun x => π x = z)
  change (∑ x ∈ t, u.mass x * f x) = ∑ x ∈ t, v.mass x * f x
  by_cases hn : t.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have eq (w : Law (∀ i, G i)) :
        (∑ y ∈ t, w.mass y * f y) = w.marginal s z * f x := by
      change _ = (∑ y ∈ t, w.mass y) * f x
      rw [sum_mul]
      apply sum_congr rfl
      intro y hy
      have h : π y = π x := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
      rw [hf y x (fun i hi => congrFun h ⟨i,hi⟩)]
    rw [eq u, eq v, hm z]
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Agreement on assignments through size d suffices for all polynomials
of degree at most d in sums of local readings. The local degree counts
every occurrence, even when a query or a position is repeated. -/
theorem agree_outside {d : ℕ}
    (hm : ∀ s : Finset R, s.card ≤ d → ∀ z, u.marginal s z = v.marginal s z)
    (y : ∀ i, J → G i → ℝ) (offset : J → ℝ)
    {P : (∀ i, G i) → ℝ} (hp : Degree (aggregate y offset) d P) :
    u.avg P = v.avg P := by
  have h := Separated.expand hp
  clear hp
  induction h with
  | add _ _ ih jh => rw [avg_add, avg_add, ih, jh]
  | term c k g cost hloc =>
    let s := univ.filter (fun i => 0 < k i)
    have hs : s.card ≤ d := calc
      s.card = ∑ _i ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ s, k i := sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
      _ ≤ ∑ i, k i := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)
      _ ≤ d := cost
    apply agree_on s (hm s hs)
    intro a b hab
    apply congrArg (fun z => c * z)
    apply prod_congr rfl
    intro i hi
    by_cases h : i ∈ s
    · rw [hab i h]
    · have hk : k i = 0 := Nat.eq_zero_of_not_pos (fun ht => h (mem_filter.mpr ⟨hi,ht⟩))
      exact zero_degree (hloc i) hk (a i) (b i)

end Law

/-- Conditions (i) and (ii) of the approximation theorem. The reference
assignment x₀ is arbitrary. A vector of positive conditional mass occurs
because the corresponding pair has positive mass under the joint law. -/
noncomputable def Conditional.ofMarginals {I R J : Type}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    {A : I → Type} [∀ i, Fintype (A i)]
    {G : R → Type} [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {d : ℕ} {occurs : (∀ i, A i) → (∀ i, G i) → Prop}
    (p : Law ((∀ i, A i) × (∀ i, G i))) (x₀ : ∀ i, A i)
    (hs : ∀ x u, 0 < p.mass (x,u) → occurs x u)
    (hp : ∀ x, 0 < ∑ u, p.mass (x,u))
    (hm : ∀ x (s : Finset R), s.card ≤ d → ∀ z,
      (p.given x (hp x)).marginal s z = (p.given x₀ (hp x₀)).marginal s z)
    (y : ∀ i, J → G i → ℝ) (offset : J → ℝ) :
    Conditional d (aggregate y offset) occurs where
  reference := p.given x₀ (hp x₀)
  atState x := p.given x (hp x)
  supported x u hu := hs x u ((div_pos_iff_of_pos_right (hp x)).mp hu)
  exactAvg x _ h := Law.agree_outside (hm x) y offset h

#print axioms Law.agree_on
#print axioms Law.agree_outside
#print axioms Conditional.ofMarginals
end Zhou
