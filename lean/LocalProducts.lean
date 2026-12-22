import PolynomialTests

/-!
# Products of local tests

An aggregate is the sum of one input function from each coordinate,
with an arbitrary constant offset. The local state spaces need not be
the same. The separation lemma retains the total degree, so it applies
both to the paired queries and to mixed monomials across blocks.
-/

namespace Zhou

open Finset

variable {I J : Type} [Fintype I] {A : I → Type}

noncomputable def aggregate (y : ∀ i, J → A i → ℝ) (a : J → ℝ) (t : J)
    (u : ∀ i, A i) : ℝ := a t + ∑ i, y i t (u i)

inductive Separated (y : ∀ i, J → A i → ℝ) : ℕ → ((∀ i, A i) → ℝ) → Prop where
  | term {d} (a : ℝ) (k : I → ℕ) (f : ∀ i, A i → ℝ)
      (cost : ∑ i, k i ≤ d) (localDeg : ∀ i, Degree (y i) (k i) (f i)) :
      Separated y d (fun x => a * ∏ i, f i (x i))
  | add {d f g} : Separated y d f → Separated y d g → Separated y d (fun x => f x + g x)

namespace Separated

variable {y : ∀ i, J → A i → ℝ} {d : ℕ} {f : (∀ i, A i) → ℝ}

theorem sum (s : Finset I) {F : I → (∀ i, A i) → ℝ}
    (h : ∀ i ∈ s, Separated y d (F i)) :
    Separated y d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using term (y := y) (d := d) 0 (fun _ => 0) (fun _ _ => 1)
        (by simp) (fun _ => Degree.const 1)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem step (a : J → ℝ) (t : J) (h : Separated y d f) :
    Separated y (d+1) (fun x => aggregate y a t x * f x) := by
  classical
  induction h with
  | add _ _ ih jh => simpa only [mul_add] using add ih jh
  | term c k g cost localDeg =>
    simp only [aggregate, add_mul, Finset.sum_mul]
    apply add
    · simpa only [mul_assoc] using
        term (y := y) (d := d+1) (a t*c) k g (Nat.le_succ_of_le cost) localDeg
    · apply sum
      intro i _
      let k' : I → ℕ := fun j => k j + if i = j then 1 else 0
      let g' : ∀ j, A j → ℝ := fun j u => (if i = j then y j t u else 1) * g j u
      have hc : ∑ j, k' j ≤ d+1 := by
        simpa only [k', sum_add_distrib, sum_ite_eq, mem_univ, if_true] using
          Nat.add_le_add_right cost 1
      have hl : ∀ j, Degree (y j) (k' j) (g' j) := by
        intro j
        by_cases he : i = j
        · subst j
          simpa only [k', g', if_true] using Degree.step t (localDeg i)
        · simpa only [k', g', if_neg he, add_zero, one_mul] using localDeg j
      have ht := term (y := y) c k' g' hc hl
      simp only [g', prod_mul_distrib, prod_ite_eq, mem_univ, if_true] at ht
      simpa only [mul_left_comm c] using ht

theorem expand {a : J → ℝ} (h : Degree (aggregate y a) d f) :
    Separated y d f := by
  induction h with
  | @const d c =>
    simpa using term (y := y) (d := d) c (fun _ => 0) (fun _ _ => 1)
        (by simp) (fun _ => Degree.const 1)
  | add _ _ ih jh => exact add ih jh
  | step i _ ih => exact step a i ih

end Separated

namespace Law

variable [DecidableEq I] [∀ i, Fintype (A i)]
variable {y : ∀ i, J → A i → ℝ} {d : ℕ} {f : (∀ i, A i) → ℝ}

/-- Products of two families of local laws agreeing up to degree d
agree on mixed terms of total degree at most d. -/
theorem agree_aggregate (u v : ∀ i, Law (A i))
    (hloc : ∀ i g, Degree (y i) d g → (u i).avg g = (v i).avg g)
    (a : J → ℝ) (hp : Degree (aggregate y a) d f) :
    (independent u).avg f = (independent v).avg f := by
  have hs := Separated.expand hp
  clear hp
  induction hs with
  | add _ _ ih jh => rw [avg_add, avg_add, ih, jh]
  | term c k g cost localDeg =>
    rw [avg_scale, avg_scale, avg_independent, avg_independent]
    congr 1
    apply prod_congr rfl
    intro i hi
    apply hloc i (g i)
    exact (localDeg i).mono ((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi).trans cost)

theorem avg_coordinate (w : ∀ i, Law (A i)) (i : I) (f : A i → ℝ) :
    (independent w).avg (fun x => f (x i)) = (w i).avg f := by
  let g : ∀ j, A j → ℝ := fun j u => if h : i = j then f (h.symm ▸ u) else 1
  have hg : ∀ j, (w j).avg (g j) = if h : i = j then (w i).avg f else 1 := by
    intro j
    by_cases he : i = j
    · subst j
      simp [g]
    · simp [g, he]
  have heq : (fun x : ∀ j, A j => ∏ j, g j (x j)) = (fun x => f (x i)) := by
    funext x
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ h
      simp [g, Ne.symm h]
    · simp
  rw [← heq, avg_independent]
  simp only [hg, dite_eq_ite, prod_ite_eq, mem_univ, if_true]

/-- If two local laws at each block agree on low-degree tests and their
target means differ by twice e_i, then every degree-d approximant to the
sum has uniform error at least the sum of e_i. -/
theorem block_lower (u v : ∀ i, Law (A i)) (g : ∀ i, A i → ℝ) (e : I → ℝ)
    (hloc : ∀ i F, Degree (y i) d F → (u i).avg F = (v i).avg F)
    (hgap : ∀ i, (u i).avg (g i) - (v i).avg (g i) = 2 * e i)
    (a : J → ℝ) (hp : Degree (aggregate y a) d f)
    (E : ℝ) (hE : ∀ x, |f x - ∑ i, g i (x i)| ≤ E) :
    ∑ i, e i ≤ E := by
  let G := fun x : ∀ i, A i => ∑ i, g i (x i)
  have hdiff : (independent u).avg G - (independent v).avg G = 2 * ∑ i, e i := by
    dsimp only [G]
    rw [avg_sum (independent u) univ (fun i x => g i (x i)),
        avg_sum (independent v) univ (fun i x => g i (x i)),
        ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [avg_coordinate, avg_coordinate, hgap]
  have he (w : Law (∀ i, A i)) : |w.avg f - w.avg G| ≤ E := by
    have h := w.error (fun x => f x + (-1) * G x) 0 E
      (fun x _ => by simpa only [neg_one_mul, sub_zero, ← sub_eq_add_neg] using hE x)
    rw [avg_add, avg_scale, neg_one_mul, sub_zero, ← sub_eq_add_neg] at h
    exact h
  have hu := abs_le.mp (he (independent u))
  have hv := abs_le.mp (he (independent v))
  linarith [agree_aggregate u v hloc a hp]

end Law

#print axioms Separated.expand
#print axioms Law.block_lower

end Zhou
