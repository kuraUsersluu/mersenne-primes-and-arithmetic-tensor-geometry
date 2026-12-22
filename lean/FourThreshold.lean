import FourFixed
import AdaptiveFour

/-!
# Exact thresholds for four adaptive power sums

N is fixed and the strategy is allowed to depend on the residue it
receives. A strategy with fewer queries can repeat an order. The output
may be the whole count or just the truth value of a particular equality.
-/

namespace FourFixed
open PowerMoments MixedMoments

variable {N t : ℕ}

/-- The residue is supplied even when the four chosen orders are fixed. -/
def Determines {α : Type} (N : ℕ) (f : ℕ → α) : Prop :=
  ∃ (s : ℕ → Strategy) (read : ℕ → ℕ × ℕ × ℕ × ℕ → α),
    ∀ xs : Data, moment xs 0 = N →
      let r := ones xs % 36
      read r (replies (s r) xs) = f (ones xs)

def fixed : Strategy :=
  ⟨3,fun _ => 4,fun _ _ => 5,fun _ _ _ => 6⟩

theorem fixed_orders (xs : Data) :
    replies fixed xs = (moment xs 4,moment xs 5,moment xs 6,moment xs 7) := rfl

private theorem sufficient {α : Type} {f : ℕ → α}
    (h : ∀ xs ys : Data, moment xs 0 = N → Agree xs ys →
      ones xs < ones ys → f (ones xs) = f (ones ys)) : Determines N f := by
  classical
  let possible := fun r transcript xs =>
    moment xs 0 = N ∧ ones xs % 36 = r ∧ replies fixed xs = transcript
  let read := fun r transcript =>
    if h : ∃ xs, possible r transcript xs then f (ones (Classical.choose h)) else f 0
  refine ⟨fun _ => fixed, read, ?_⟩
  intro xs hx
  let r := ones xs % 36
  let transcript := replies fixed xs
  have hp : ∃ ys, possible r transcript ys := ⟨xs,hx,rfl,rfl⟩
  change read r transcript = _
  dsimp only [read]
  rw [dif_pos hp]
  let ys := Classical.choose hp
  change f (ones ys) = _
  obtain ⟨hy,hr,hm⟩ := Classical.choose_spec hp
  change replies fixed ys = replies fixed xs at hm
  simp only [fixed_orders,Prod.mk.injEq] at hm
  have ha : Agree ys xs := ⟨hy.trans hx.symm,hr,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2⟩
  rcases lt_trichotomy (ones ys) (ones xs) with hlt | he | hgt
  · exact h ys xs hy ha hlt
  · exact congrArg f he
  · exact (h xs ys hx ha.symm hgt).symm

theorem obstruction {α : Type} {f : ℕ → α} (h : t + 38094968 ≤ N)
    (hsep : ∀ u, t < u → f t ≠ f u) : ¬Determines N f := by
  rintro ⟨s,read,hs⟩
  obtain ⟨xs,ys,hx,hy,ht,hu,hr,he⟩ := AdaptiveFour.adaptive_four (s (t%36)) N t h
  have ax := hs xs hx
  have ay := hs ys hy
  dsimp only at ax ay
  rw [ht, he] at ax
  rw [← hr, ht] at ay
  exact hsep _ hu (ax.symm.trans ay)

theorem recovery : Determines N id ↔ N < 38094968 := by
  constructor
  · intro h
    by_contra! hge
    exact obstruction (t:=0) (by omega) (fun _ hu => ne_of_lt hu) h
  · intro hn
    apply sufficient
    intro xs ys hx h hlt
    have := (gap h hlt).2
    omega

theorem decision (ht : t < 37748736) :
    Determines N (fun u => u = t) ↔ N < t + 38094968 := by
  constructor
  · intro h
    by_contra! hge
    exact obstruction hge (fun u hu he => (ne_of_gt hu) (he.mp rfl)) h
  · intro hn
    apply sufficient
    intro xs ys hx h hlt
    obtain ⟨ha,hb⟩ := gap h hlt
    exact propext ⟨fun he => by omega, fun he => by omega⟩

theorem thirty_one : Determines N (fun u => u = 31) ↔ N < 38094999 :=
  decision (by decide)

#print axioms fixed_orders
#print axioms obstruction
#print axioms recovery
#print axioms decision
#print axioms thirty_one
end FourFixed
