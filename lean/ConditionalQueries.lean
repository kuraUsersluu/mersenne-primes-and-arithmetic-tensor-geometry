import PairLaws

/-!
# Polynomial queries with only partial Cartesian support

A sample consists of distinguished coordinates x and an outside state u.
A predicate records which combinations occur. A single arithmetic
parameter may yield a strict subset of the Cartesian product.
-/

namespace Zhou

open Finset

variable {I J Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
variable {A : I → Type} [∀ i, Fintype (A i)]

def reading (j : J) (r : J → ℝ) : ℝ := r j

/-- Exact conditional averaging is needed only on the outside polynomial
tests. The reference law is fixed and each conditional law is supported
on combinations actually present. -/
structure Conditional (d : ℕ) (outside : J → Ω → ℝ)
    (occurs : (∀ i, A i) → Ω → Prop) where
  reference : Law Ω
  atState : (∀ i, A i) → Law Ω
  supported : ∀ x u, 0 < (atState x).mass u → occurs x u
  exactAvg : ∀ x g, Degree outside d g → (atState x).avg g = reference.avg g

namespace Conditional

variable {d : ℕ} {outside : J → Ω → ℝ}
variable {occurs : (∀ i, A i) → Ω → Prop}

/-- Explicitly combine the conditional laws with the bit-dependent laws
on the distinguished coordinates. The conclusion is a single Boolean
polynomial with the given degree bound and no increase in error. -/
theorem transfer (D : Conditional d outside occurs) (y : ∀ i, J → A i → ℝ)
    (w : ∀ i, Bool → Law (A i)) (flag : ∀ i, A i → Bool)
    (hw : ∀ i b x, 0 < (w i b).mass x → flag i x = b)
    (a : ℕ) (ha : a = 1 ∨ (a = 2 ∧ ∀ i j, (w i false).avg (y i j) = (w i true).avg (y i j)))
    {P : (J → ℝ) → ℝ} (hp : Degree reading d P)
    (F : (I → Bool) → ℝ) (E : ℝ)
    (hE : ∀ x u, occurs x u →
        |P (fun j => outside j u + ∑ i, y i j (x i)) - F (fun i => flag i (x i))| ≤ E) :
    ∃ Q, Degree bit (d/a) Q ∧ ∀ b, |Q b - F b| ≤ E := by
  let L := fun (u : Ω) (x : ∀ i, A i) (j : J) => outside j u + ∑ i, y i j (x i)
  apply Law.project_error y w a ha (fun u j => outside j u) D.reference
      (fun u x => P (L u x)) (d := d)
  · intro u
    exact hp.pullback (L u)
  · intro b x hx
    have he : (fun i => flag i (x i)) = b := by
      funext i
      apply hw
      by_contra! h
      have hz := le_antisymm h ((w i (b i)).nonneg _)
      have ht := prod_eq_zero (s := (univ : Finset I)) (mem_univ i)
          (f := fun j => (w j (b j)).mass (x j)) hz
      exact lt_irrefl 0 (ht ▸ (show 0 < ∏ j, (w j (b j)).mass (x j) from hx))
    have hdeg : Degree outside d (fun u => P (L u x)) := by
      have hp' := hp.pullback (fun u => L u x)
      have h := hp'.substitute (y := outside) (e := 1) fun j =>
        Degree.add (Degree.input outside j) (Degree.const (∑ i, y i j (x i)))
      simpa only [Nat.mul_one] using h
    rw [← D.exactAvg x _ hdeg]
    apply Law.error
    intro u hu
    rw [← he]
    exact hE x u (D.supported x u hu)

variable {B C : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (C i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- The first lower bound in the paired-query theorem. Query classes are
nonzero by type. The flags use only the first member of each pair. -/
theorem paired {supports : (∀ i, Option (B i) × Option (C i)) → Ω → Prop}
    (D : Conditional d outside supports)
    (small : ∀ i, Fintype.card (C i) ≤ Fintype.card (B i))
    (s : ∀ i, J → B i) (t : ∀ i, J → C i)
    {P : (J → ℝ) → ℝ} (hp : Degree reading d P)
    (F : (I → Bool) → ℝ) (E : ℝ)
    (hE : ∀ x u, supports x u →
        |P (fun j => outside j u + ∑ i,
          (matchAt (s i j) (x i).1 + matchAt (t i j) (x i).2))
          - F (fun i => nonzero (x i).1)| ≤ E) :
    ∃ Q, Degree bit (d/2) Q ∧ ∀ b, |Q b - F b| ≤ E := by
  refine D.transfer
    (fun i j x => matchAt (s i j) x.1 + matchAt (t i j) x.2)
    (fun i => Law.pair (small i)) (fun _ x => nonzero x.1)
    (fun i => Law.pair_bit (small i)) 2 (Or.inr ⟨rfl, ?_⟩) hp F E hE
  intro i j
  exact (Law.pair_mean (small i) false (s i j) (t i j)).trans
    (Law.pair_mean (small i) true (s i j) (t i j)).symm

omit [∀ i, DecidableEq (B i)] in
/-- After excluding at least one nonzero class the lower bound needs no
auxiliary positions. Here B i consists of the allowed nonzero classes,
and y may be any response table on these local states. -/
theorem single {supports : (∀ i, Option (B i)) → Ω → Prop}
    (D : Conditional d outside supports) (y : ∀ i, J → Option (B i) → ℝ)
    {P : (J → ℝ) → ℝ} (hp : Degree reading d P)
    (F : (I → Bool) → ℝ) (E : ℝ)
    (hE : ∀ x u, supports x u →
        |P (fun j => outside j u + ∑ i, y i j (x i)) - F (fun i => nonzero (x i))| ≤ E) :
    ∃ Q, Degree bit d Q ∧ ∀ b, |Q b - F b| ≤ E := by
  simpa only [Nat.div_one] using D.transfer y
    (fun i => Law.selected (B i)) (fun _ => nonzero)
    (fun _ => Law.selected_bit) 1 (Or.inl rfl) hp F E hE

end Conditional

#print axioms Conditional.paired
#print axioms Conditional.single

end Zhou
