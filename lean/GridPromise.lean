import GridFlags
import GridExpressions

/-!
# Additional coordinates known to be nonzero

A list of probes on V may include coordinates outside U. Their targets
are promised to be nonzero, but their individual values are unknown.
The degree required for a function of the count in I ⊆ U is unchanged.
-/

namespace GridBlock
open Finset

variable {U V I : Finset ℕ} {L : ℕ → ℕ} {d : ℕ}

def Admissible (V U : Finset ℕ) (L x : ℕ → ℕ) : Prop :=
  Legal V L x ∧ ∀ i ∈ V \ U, x i ≠ 0

def WithPromise (V U : Finset ℕ) (L : ℕ → ℕ) (d : ℕ) (f : (ℕ → ℕ) → ℚ) : Prop :=
  ∃ g, Degree V L d g ∧ ∀ x, Admissible V U L x → g x = f x

private theorem extend_response (hU : U ⊆ V) (hL : ∀ i ∈ V, 0 < L i)
    {u : ℕ → ℕ} (hu : Probe U L u) :
    WithPromise V U L 1 (answers U u) := by
  obtain ⟨g,hg,he⟩ := (mixed hL hU hu).sub
    (Represents.const (∑ i ∈ V \ U, weights L i))
  refine ⟨g,hg,fun x hx => ?_⟩
  have hw : weighted (V \ U) (weights L) x = ∑ i ∈ V \ U, weights L i :=
    sum_congr rfl fun i hi => by simp [flag, hx.2 i hi]
  simp only [he x hx.1, hw, add_sub_cancel_right]

private theorem extend_degree (hU : U ⊆ V) (hL : ∀ i ∈ V, 0 < L i)
    {f : (ℕ → ℕ) → ℚ} (hf : Degree U L d f) : WithPromise V U L d f := by
  induction hf with
  | const a => exact ⟨_,.const a,fun _ _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨h,hh,eh⟩ := jh
    exact ⟨_,.add hg hh,fun x hx => congrArg₂ (· + ·) (eg x hx) (eh x hx)⟩
  | step hu b _ ih =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨h,hh,eh⟩ := extend_response hU hL hu
    refine ⟨_,?_,fun x hx => congrArg₂ (· * ·) (congrArg (· + b) (eh x hx)) (eg x hx)⟩
    exact ((hh.add (.const b)).mul hg).mono (by omega)

private def pad (U : Finset ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := if i ∈ U then x i else 1

private theorem padded (hU : U ⊆ V) {f : (ℕ → ℕ) → ℚ} (hf : Degree V L d f) :
    Degree U L d (fun x => f (pad U x)) := by
  induction hf with
  | const a => exact .const a
  | add _ _ ih jh => exact .add ih jh
  | @step d f u hu b _ ih =>
    have hfix (x : ℕ → ℕ) :
        answers V u (pad U x) + b =
        answers U u x + (answers (V \ U) u (fun _ => 1) + b) := by
      have h₁ : answers U u (pad U x) = answers U u x :=
        sum_congr rfl fun i hi => by simp [pad,hi]
      have h₂ : answers (V \ U) u (pad U x) = answers (V \ U) u (fun _ => 1) :=
        sum_congr rfl fun i hi => by simp [pad,(mem_sdiff.mp hi).2]
      have h₃ : answers (V \ U) u (pad U x) + answers U u (pad U x) =
          answers V u (pad U x) := sum_sdiff hU
      rw [← h₃, h₁, h₂]
      ring
    simp_rw [hfix]
    exact .step (u := u) (fun i hi => hu i (hU hi)) _ ih

theorem promise_iff (hU : U ⊆ V) (hL : ∀ i ∈ V, 0 < L i) (hI : I ⊆ U) (F : ℕ → ℚ) :
    WithPromise V U L d (fun x => F (hits I x)) ↔
    Represents U L d (fun x => F (hits I x)) := by
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨_, padded hU hg, fun x hx => ?_⟩
    have ha : Admissible V U L (pad U x) := by
      constructor
      · intro i hi
        unfold pad
        split
        · exact hx i (by assumption)
        · exact hL _ hi
      · intro i hi
        simp [pad, (mem_sdiff.mp hi).2]
    have hh : hits I (pad U x) = hits I x := by
      unfold hits
      apply congrArg Finset.card
      exact filter_congr fun i hi => by simp [pad, hI hi]
    exact (he _ ha).trans (congrArg F hh)
  · rintro ⟨g,hg,he⟩
    obtain ⟨f,hf,ef⟩ := extend_degree hU hL hg
    exact ⟨_,hf,fun x hx => (ef x hx).trans (he x (fun i hi => hx.1 i (hU hi)))⟩

/-- The centering term in the grid queries is independent of the target. -/
def response (V : Finset ℕ) (L u x : ℕ → ℕ) : ℚ :=
  ∑ i ∈ V, ((if u i + 1 = x i then (1:ℚ) else 0) - ((L i : ℚ)+1)⁻¹)

theorem centered_iff {f : (ℕ → ℕ) → ℚ} :
    WithPromise V U L d f ↔
      ∃ (k : ℕ) (u : Fin k → ℕ → ℕ), (∀ i, Probe V L (u i)) ∧
      ∃ P : MvPolynomial (Fin k) ℚ, P.totalDegree ≤ d ∧
      ∀ x, Admissible V U L x →
        MvPolynomial.eval (fun i => response V L (u i) x) P = f x := by
  let a : ℚ := -∑ i ∈ V, ((L i : ℚ)+1)⁻¹
  have h (u x : ℕ → ℕ) : response V L u x = answers V u x + a := by
    rw [response, sum_sub_distrib, sub_eq_add_neg]
    rfl
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨k,u,hu,hc⟩ := probe_menu V L
    obtain ⟨P,hp,eq⟩ := hg.exists_mvPolynomial hc (fun _ => a)
    refine ⟨k,u,hu,P,hp,fun x hx => ?_⟩
    simp_rw [h]
    exact (eq x).trans (he x hx)
  · rintro ⟨k,u,hu,P,hp,he⟩
    refine ⟨_,(Degree.eval hu (fun _ => a) P).mono hp,fun x hx => ?_⟩
    simp_rw [h] at he
    exact he x hx

#print axioms promise_iff
#print axioms centered_iff

end GridBlock
