import FourLast
import FourConcentration
import FourExceptional
import FourTen
import FourPadding
import FourAdversary

/-!
# Optimal strategies in the next two ranges of prescribed multiplicities

A strategy asks only for functions of the replies so far. The predicate
for switching from order four uses a possible pair in the same class of
replies, not the unknown input. Its residue is fixed by t in such a pair.
-/

open FourFixed FourComparison FourRoots PowerMoments MixedMoments
namespace FourStrategies

/-- A possible pair after the replies a,b,c at 5,7,6. -/
def Pair (N t a b c : ℕ) (F G : Data) : Prop :=
  moment F 0 = N ∧ ones F = t ∧ ones G ≠ t ∧ Agree F G ∧
    moment F 5 = a ∧ moment F 7 = b ∧ moment F 6 = c

def Ambiguous (N t a b c : ℕ) : Prop := ∃ F G, Pair N t a b c F G

def AtThree (N t a b c : ℕ) : Prop :=
  ∃ F G, Pair N t a b c F G ∧
    346000 ≤ atIndex (record F) 3 ∧ 232 ≤ atIndex (record F) 5

open scoped Classical in
noncomputable def lastFirst (t a b c : ℕ) : Fin 7 :=
  if Ambiguous (t+360753) t a b c then
    if AtThree (t+360753) t a b c then 2 else 0
  else 3

noncomputable def firstStrategy (t : ℕ) : Strategy :=
  ⟨4,fun _ => 6,fun _ _ => 5,lastFirst t⟩

def reference (t : ℕ) : Data := [(0,t),(10,348393),(12,232)]

def matchesTen (t a b : ℕ) : Prop :=
  a = moment (reference t) 5 ∧ b = moment (reference t) 7

open scoped Classical in
noncomputable def secondStrategy (t : ℕ) : Strategy :=
  ⟨4,fun _ => 6,fun a b => if matchesTen t a b then 3 else 5,
    fun a b c => if matchesTen t a b then
        if c = moment (reference t) 4 then 0 else 5
      else if Ambiguous (t+348625) t a b c then 0 else 3⟩

variable {N t : ℕ} {P Q F G : Data}

structure Opposite (N t : ℕ) (P Q : Data) : Prop where
  left : moment P 0 = N
  right : moment Q 0 = N
  target : ones P = t
  other : ones Q ≠ t
  same : ones P % 36 = ones Q % 36
  five : moment P 5 = moment Q 5
  seven : moment P 7 = moment Q 7

namespace Opposite
variable (e : Opposite N t P Q)
include e

theorem pair (h6 : moment P 6 = moment Q 6) (h4 : moment P 4 = moment Q 4) :
    Pair N t (moment P 5) (moment P 7) (moment P 6) P Q :=
  ⟨e.left,e.target,e.other,⟨e.left.trans e.right.symm,e.same,h4,e.five,h6,e.seven⟩,rfl,rfl,rfl⟩

theorem candidates (hu : t < 113246208) (hn : N ≤ t+360753)
    (h6 : moment P 6 = moment Q 6)
    (h : Pair N t (moment P 5) (moment P 7) (moment P 6) F G)
    {d : ℤ} (hd : 3 ≤ d) (hf : 346000 ≤ atIndex (record F) d) :
    Candidates P Q F d := by
  obtain ⟨hs,ho,_,_,h5f,h7f,h6f⟩ := h
  refine ⟨e.left.trans e.right.symm,e.left.trans hs.symm,e.target.trans ho.symm,
    fun h => e.other (h.symm.trans e.target),e.same,
    by rw [e.target]; exact hu,by rw [e.left,e.target]; exact hn,hd,hf,?_,?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact h5f.symm
    · exact h6f.symm
    · exact h7f.symm
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact e.five
    · exact h6
    · exact e.seven

theorem first_pair (hN : N = t+360753) (ht : t < 75497472) (h6 : moment P 6 = moment Q 6)
    (hl : moment P ((lastFirst t (moment P 5) (moment P 7) (moment P 6)).val+1) =
          moment Q ((lastFirst t (moment P 5) (moment P 7) (moment P 6)).val+1)) : False := by
  subst N
  unfold lastFirst at hl
  split at hl
  · next ha =>
    split at hl
    · next h3 =>
      obtain ⟨F,G,h,hf,hf'⟩ := h3
      exact FourLast.third (e.candidates (by omega) (by omega) h6 h (by decide : (3:ℤ) ≤ 3) hf)
        (by rw [e.target]; exact ht) hf' hl
    · next h3 =>
      obtain ⟨F,G,h⟩ := ha
      have hs := h.1
      have ho := h.2.1
      have hn := h.2.2.1
      obtain ⟨d,hd,hdu,hf,h2,h4,h5⟩ := FourConcentration.first h.2.2.2.1 (by omega)
        (by omega) (by omega)
      have hl4 : 4 ≤ d := by
        by_contra hh
        have hde : d = 3 := by omega
        subst d
        exact h3 ⟨F,G,h,hf,h2⟩
      exact FourLast.short (e.candidates (by omega) (by omega) h6 h hd hf)
        ⟨hl4,hdu⟩ (h4 hl4) h5 h2 hl
  · next ha => exact ha ⟨P,Q,e.pair h6 hl⟩

theorem ordinary (hN : N = t+348625) (ht : t < 113246208)
    (hn : ¬ matchesTen t (moment P 5) (moment P 7)) (h6 : moment P 6 = moment Q 6)
    (ha : Ambiguous N t (moment P 5) (moment P 7) (moment P 6))
    (h1 : moment P 1 = moment Q 1) : False := by
  obtain ⟨F,G,h⟩ := ha
  obtain ⟨hs,ho,hg,he,h5,h7,_⟩ := id h
  obtain ⟨d,hd,hu,hf,h2,h10⟩ := FourConcentration.second he (by omega) (by omega) (by omega)
  have hd9 : d ≤ 9 := by
    by_contra hh
    apply hn
    rw [matchesTen,← h5,← h7]
    exact (FourTen.match_ten F t d ⟨hd,hu⟩ ho (hs.trans hN) hf h2 h10).mpr (by omega)
  exact FourLast.one (e.candidates ht (by omega) h6 h hd hf) hd9 (by omega) h1

theorem differs (hN : N = t+348625) (ht : t < 113246208)
    (hy : matchesTen t (moment P 5) (moment P 7)) (h4 : moment P 4 = moment Q 4)
    (hne : moment P 4 ≠ moment (reference t) 4) (h6 : moment P 6 = moment Q 6) : False := by
  have hs := e.left.trans hN
  have ho := e.target
  have hg := e.other
  obtain ⟨d,hd,hu,hf,h2,h10⟩ :=
    FourConcentration.second (e.pair h6 h4).2.2.2.1 (by omega) (by omega) (by omega)
  have he := (FourTen.match_ten P t d ⟨hd,hu⟩ ho hs hf h2 h10).mp hy
  exact hne (FourTen.four P t d ⟨hd,hu⟩ ho hs hf h2 h10 he)

theorem exceptional (hN : N = t+348625) (ht : t < 113246208)
    (hy : matchesTen t (moment P 5) (moment P 7)) (h4 : moment P 4 = moment Q 4)
    (he : moment P 4 = moment (reference t) 4) (h1 : moment P 1 = moment Q 1) : False := by
  apply FourExceptional.exclude P Q t ht (e.left.trans hN) (e.right.trans hN)
    e.target e.other e.same
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact he
    · exact hy.1
    · exact hy.2
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact h1
    · exact h4
    · exact e.five
    · exact e.seven

end Opposite

theorem first_success (t : ℕ) (ht : t < 75497472) :
    Determines (t+360753) (fun u => u = t) := by
  apply decide_by _ _ (firstStrategy t)
  intro P Q hp hq ho hn hr he
  simp only [replies,firstStrategy,Prod.mk.injEq] at he
  obtain ⟨h5,h7,h6,hl⟩ := he
  rw [← h5,← h7,← h6] at hl
  have e : Opposite (t+360753) t P Q := ⟨hp,hq,ho,hn,hr,h5,h7⟩
  exact e.first_pair rfl ht h6 hl

theorem second_success (t : ℕ) (ht : t < 113246208) :
    Determines (t+348625) (fun u => u = t) := by
  classical
  apply decide_by _ _ (secondStrategy t)
  intro P Q hp hq ho hn hr he
  simp only [replies,secondStrategy,Prod.mk.injEq] at he
  obtain ⟨h5,h7,hc,hl⟩ := he
  have e : Opposite (t+348625) t P Q := ⟨hp,hq,ho,hn,hr,h5,h7⟩
  rw [← h5,← h7] at hc hl
  rw [← hc] at hl
  by_cases hy : matchesTen t (moment P ((4 : Fin 7).val+1)) (moment P ((6 : Fin 7).val+1))
  · simp only [if_pos hy] at hc hl
    split at hl
    · next he => exact e.exceptional rfl ht hy hc he hl
    · next hne => exact e.differs rfl ht hy hc hne hl
  · simp only [if_neg hy] at hc hl
    split at hl
    · next ha => exact e.ordinary rfl ht hy hc ha hl
    · next ha => exact ha ⟨P,Q,e.pair hc hl⟩

theorem first (N t : ℕ) (hl : 37748736 ≤ t) (hu : t < 75497472) :
    Determines N (fun u => u = t) ↔ N < t+360754 := by
  constructor
  · intro h
    by_contra! hn
    apply defeats N t _ h
    intro s
    obtain ⟨P,Q,hp,hq,ho,hlt,hr,he⟩ := FourAdversary.first s N t hl hn
    exact ⟨P,Q,hp,hq,ho,ne_of_lt hlt,hr,he⟩
  · intro hn
    exact smaller N (t+360753) t (by omega) (first_success t hu)

theorem second (N t : ℕ) (hl : 75497472 ≤ t) (hu : t < 113246208) :
    Determines N (fun u => u = t) ↔ N < t+348626 := by
  constructor
  · intro h
    by_contra! hn
    apply defeats N t _ h
    intro s
    obtain ⟨P,Q,hp,hq,ho,hlt,hr,he⟩ := FourAdversary.second s N t hl hn
    exact ⟨P,Q,hp,hq,ho,ne_of_lt hlt,hr,he⟩
  · intro hn
    exact smaller N (t+348625) t (by omega) (second_success t hu)

#print axioms first_success
#print axioms second_success
#print axioms first
#print axioms second
end FourStrategies
