import GridRepresentation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Total degree in the match counts

`degree_iff_mvPolynomial` identifies the inductive degree bound with evaluation
of a rational polynomial on a finite list of probes. The equality holds for
every target. In `represents_iff_mvPolynomial` it is required only on legal
targets. Each list is fixed before the target is chosen.

For a response shifted by `a i`, the factor `X i + C (c - a i)` recovers the
count shifted by `c`. The two equivalences therefore use unshifted counts.
-/

namespace GridBlock

open Finset MvPolynomial

variable {U : Finset ℕ} {L : ℕ → ℕ} {d : ℕ} {f : (ℕ → ℕ) → ℚ}
variable {σ : Type*} {u : σ → ℕ → ℕ}

private theorem degree_sum {ι : Type*} (S : Finset ι) (F : ι → (ℕ → ℕ) → ℚ)
    (h : ∀ i ∈ S, Degree U L d (F i)) :
    Degree U L d (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem degree_product (hu : ∀ i, Probe U L (u i)) (a : σ → ℚ)
    (e : σ → ℕ) (S : Finset σ) :
    Degree U L (∑ i ∈ S, e i) (fun x => ∏ i ∈ S, (answers U (u i) x + a i) ^ e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty]; exact .const 1
  | @insert i S hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    refine Degree.mul ?_ ih
    generalize e i = n
    induction n with
    | zero => simp only [pow_zero]; exact .const 1
    | succ n hn => simp_rw [pow_succ']; exact .step (hu i) (a i) hn

/-- For any fixed probes and offsets, an evaluated polynomial costs at most
its total degree. Only the finitely many variables in its monomials occur. -/
theorem Degree.eval (hu : ∀ i, Probe U L (u i)) (a : σ → ℚ) (P : MvPolynomial σ ℚ) :
    Degree U L P.totalDegree (fun x => MvPolynomial.eval (fun i => answers U (u i) x + a i) P) := by
  simp_rw [eval_eq]
  apply degree_sum
  intro e he
  exact ((degree_product hu a e e.support).scale (P.coeff e)).mono (le_totalDegree he)

/-- If the list covers all choices on the free coordinates, it suffices for
every degree bound. It may come with any prescribed offsets. -/
theorem Degree.exists_mvPolynomial (hf : Degree U L d f)
    (cover : ∀ v, Probe U L v → ∃ i, ∀ j ∈ U, u i j = v j) (a : σ → ℚ) :
    ∃ P : MvPolynomial σ ℚ, P.totalDegree ≤ d ∧
      ∀ x, MvPolynomial.eval (fun i => answers U (u i) x + a i) P = f x := by
  induction hf with
  | const c => exact ⟨C c, by simp, fun _ => eval_C c⟩
  | add _ _ ih jh =>
    obtain ⟨P, hp, he⟩ := ih
    obtain ⟨Q, hq, he'⟩ := jh
    refine ⟨P + Q, (totalDegree_add P Q).trans (max_le hp hq), ?_⟩
    intro x
    rw [eval_add, he, he']
  | @step d g v hv c _ ih =>
    obtain ⟨i, hi⟩ := cover v hv
    obtain ⟨P, hp, he⟩ := ih
    refine ⟨(X i + C (c - a i)) * P, (totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [Nat.add_comm d 1]
      exact Nat.add_le_add ((totalDegree_add _ _).trans
        (by rw [totalDegree_X, totalDegree_C]; exact le_rfl)) hp
    · intro x
      have hv' : answers U (u i) x = answers U v x :=
        sum_congr rfl fun j hj => by rw [hi j hj]
      rw [eval_mul, eval_add, eval_X, eval_C, hv', he, add_assoc, add_sub_cancel]

/-- Enumerate all restrictions to `U`, extending each by zero outside `U`.
This includes the case of an empty list when some `L i` on `U` is zero. -/
theorem probe_menu (U : Finset ℕ) (L : ℕ → ℕ) :
    ∃ (k : ℕ) (u : Fin k → ℕ → ℕ), (∀ i, Probe U L (u i)) ∧
      ∀ v, Probe U L v → ∃ i, ∀ j ∈ U, u i j = v j := by
  let e := Fintype.equivFin (∀ i : U, Fin (L i))
  refine ⟨_, fun i j => if h : j ∈ U then (e.symm i ⟨j, h⟩).val else 0, ?_, ?_⟩
  · intro i j hj
    simpa only [dif_pos hj] using (e.symm i ⟨j, hj⟩).isLt
  · intro v hv
    refine ⟨e (fun j => ⟨v j, hv j j.property⟩), ?_⟩
    intro j hj
    simp only [dif_pos hj, e.symm_apply_apply]

theorem degree_iff_mvPolynomial :
    Degree U L d f ↔ ∃ (k : ℕ) (u : Fin k → ℕ → ℕ), (∀ i, Probe U L (u i)) ∧
      ∃ P : MvPolynomial (Fin k) ℚ, P.totalDegree ≤ d ∧
        ∀ x, MvPolynomial.eval (fun i => answers U (u i) x) P = f x := by
  constructor
  · intro hf
    obtain ⟨k, u, hu, cover⟩ := probe_menu U L
    refine ⟨k, u, hu, ?_⟩
    simpa only [add_zero] using hf.exists_mvPolynomial cover (fun _ => 0)
  · rintro ⟨k, u, hu, P, hp, he⟩
    rw [← funext he]
    simpa only [add_zero] using (Degree.eval hu (fun _ => 0) P).mono hp

theorem represents_iff_mvPolynomial :
    Represents U L d f ↔ ∃ (k : ℕ) (u : Fin k → ℕ → ℕ), (∀ i, Probe U L (u i)) ∧
      ∃ P : MvPolynomial (Fin k) ℚ, P.totalDegree ≤ d ∧
        ∀ x, Legal U L x → MvPolynomial.eval (fun i => answers U (u i) x) P = f x := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨k, u, hu, P, hp, he⟩ := degree_iff_mvPolynomial.mp hg
    exact ⟨k, u, hu, P, hp, fun x hx => (he x).trans (h x hx)⟩
  · rintro ⟨k, u, hu, P, hp, he⟩
    exact ⟨_, degree_iff_mvPolynomial.mpr ⟨k, u, hu, P, hp, fun _ => rfl⟩, he⟩

#print axioms Degree.eval
#print axioms Degree.exists_mvPolynomial
#print axioms probe_menu
#print axioms degree_iff_mvPolynomial
#print axioms represents_iff_mvPolynomial

end GridBlock
