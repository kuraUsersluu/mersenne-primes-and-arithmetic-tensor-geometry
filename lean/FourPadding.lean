import FourThreshold

/-!
# Transferring a decision to smaller inputs

Adding w twos leaves the number of ones unchanged. We adjust each
reply before the strategy chooses its next order. The adjustment is
therefore valid even for a strategy that uses all preceding replies.
-/

open PowerMoments MixedMoments
namespace FourFixed

private def answer (w : ℕ) (i : Fin 7) (a : ℕ) : ℕ := w * 2^(i.val+1) + a

private def simulate (w : ℕ) (s : Strategy) : Strategy where
  first := s.first
  second a := s.second (answer w s.first a)
  third a b :=
    let x := answer w s.first a
    s.third x (answer w (s.second x) b)
  fourth a b c :=
    let x := answer w s.first a
    let y := answer w (s.second x) b
    s.fourth x y (answer w (s.third x y) c)

private def adjust (w : ℕ) (s : Strategy) (v : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a,b,c,d) := v
  let q := simulate w s
  (answer w q.first a, answer w (q.second a) b,
   answer w (q.third a b) c, answer w (q.fourth a b c) d)

private theorem simulate_replies (w : ℕ) (s : Strategy) (P : Data) :
    adjust w s (replies (simulate w s) P) = replies s ((1,w)::P) := rfl

theorem smaller (N M t : ℕ) (hn : N ≤ M) (h : Determines M (fun u => u = t)) :
    Determines N (fun u => u = t) := by
  obtain ⟨s,read,hs⟩ := h
  let w := M-N
  refine ⟨fun r => simulate w (s r), fun r v => read r (adjust w (s r) v), ?_⟩
  intro P hP
  have hm : moment ((1,w)::P) 0 = M := by
    rw [moment,pow_zero,mul_one,hP]
    exact Nat.sub_add_cancel hn
  have ho : ones ((1,w)::P) = ones P := by simp [ones]
  have he := hs _ hm
  dsimp only at he ⊢
  rw [ho] at he
  rw [simulate_replies]
  exact he

/-- A decision is possible if the replies and residue separate inputs
having exactly t ones from every other input of the same size. -/
theorem decide_by (N t : ℕ) (s : Strategy)
    (h : ∀ P Q : Data, moment P 0 = N → moment Q 0 = N → ones P = t → ones Q ≠ t →
      ones P % 36 = ones Q % 36 → replies s P = replies s Q → False) :
    Determines N (fun u => u = t) := by
  refine ⟨fun _ => s, fun r v => ∃ P : Data,
    moment P 0 = N ∧ ones P = t ∧ ones P % 36 = r ∧ replies s P = v, ?_⟩
  intro Q hQ
  apply propext
  constructor
  · rintro ⟨P,hP,ht,hr,he⟩
    by_contra hne
    exact h P Q hP hQ ht hne hr he
  · intro ht
    exact ⟨Q,hQ,ht,rfl,rfl⟩

/-- Only the strategy chosen at residue t modulo 36 needs a witness. -/
theorem defeats (N t : ℕ)
    (h : ∀ s : Strategy, ∃ P Q : Data, moment P 0 = N ∧ moment Q 0 = N ∧
      ones P = t ∧ ones Q ≠ t ∧ ones P % 36 = ones Q % 36 ∧ replies s P = replies s Q) :
    ¬Determines N (fun u => u = t) := by
  rintro ⟨s,read,hs⟩
  obtain ⟨P,Q,hP,hQ,ht,hne,hr,he⟩ := h (s (t%36))
  have hp := hs P hP
  have hq := hs Q hQ
  dsimp only at hp hq
  rw [ht,he] at hp
  rw [← hr,ht] at hq
  exact hne ((hp.symm.trans hq).mp rfl)

#print axioms smaller
#print axioms decide_by
#print axioms defeats

end FourFixed
