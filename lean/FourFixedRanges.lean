import FourSwitch
import FourConcentration
import FourHigher
import FourHigherFixed

/-!
# Fixed orders in the first five ranges of the target count

Orders four through seven suffice below each threshold. For the
converse the four orders may be chosen as a function of the residue.
At the prescribed count t, only their values at t modulo 36 matter.
-/

open FourFixed FourRoots FourSwitch PowerMoments MixedMoments
namespace FourFixedRanges

private theorem sufficient (N t : ℕ)
    (h : ∀ F G : Data, moment F 0 = N → ones F = t → Agree F G → ones F ≠ ones G → False) :
    FixedDecision N t := by
  refine ⟨fun _ => 3,fun _ => 4,fun _ => 5,fun _ => 6,fun r v =>
    ∃ F : Data, moment F 0 = N ∧ ones F = t ∧
      ones F % 36 = r ∧ replies FourFixed.fixed F = v, ?_⟩
  intro G hG
  apply propext
  constructor
  · rintro ⟨F,hF,ht,hr,he⟩
    change replies FourFixed.fixed F = replies FourFixed.fixed G at he
    simp only [FourFixed.fixed_orders,Prod.mk.injEq] at he
    have ha : Agree F G := ⟨hF.trans hG.symm,hr,he.1,he.2.1,he.2.2.1,he.2.2.2⟩
    by_contra hn
    exact h F G hF ht ha (by omega)
  · intro ht
    exact ⟨G,hG,ht,rfl,rfl⟩

private theorem failure (N t : ℕ)
    (h : ∀ i j k l : Fin 7, ∃ F G : Data, moment F 0 = N ∧ moment G 0 = N ∧
      ones F = t ∧ ones G < t ∧ ones F % 36 = ones G % 36 ∧
      replies (FourNonadaptive.fixed i j k l) F = replies (FourNonadaptive.fixed i j k l) G) :
    ¬ FixedDecision N t := by
  rintro ⟨i,j,k,l,read,hs⟩
  let r := t % 36
  obtain ⟨F,G,hF,hG,ht,hlt,hr,he⟩ := h (i r) (j r) (k r) (l r)
  have hf := hs F hF
  have hg := hs G hG
  dsimp only at hf hg
  rw [ht] at hf
  rw [← hr,ht] at hg
  have eq : (t = t) = (ones G = t) := hf.symm.trans ((congrArg (read r) he).trans hg)
  exact (ne_of_lt hlt) (eq.mp rfl)

theorem low (N t : ℕ) (ht : t < 37748736) :
    FixedDecision N t ↔ N < t + 38094968 := by
  constructor
  · rintro ⟨i,j,k,l,read,hs⟩
    apply (FourFixed.decision ht).mp
    exact ⟨fun r => FourNonadaptive.fixed (i r) (j r) (k r) (l r),read,hs⟩
  · intro hn
    apply sufficient
    intro F G hF ho ha hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (gap ha hlt).2
      omega
    · have := (gap ha.symm hgt).1
      omega

theorem middle (N t : ℕ) (hl : 37748736 ≤ t) (ht : t < 113246208) :
    FixedDecision N t ↔ N < t + 346232 :=
  FourSwitch.fixed_threshold N t hl ht

private theorem third_lower (N t : ℕ) (ht : t < 150994944)
    (hn : N < t + 333584) : FixedDecision N t := by
  apply sufficient
  intro F G hF ho ha hne
  obtain ⟨R,c⟩ := FourConcentration.make ha hne (by omega)
  have hh := c.diff
  have hp := c.pos
  have he := c.mult
  obtain ⟨hl,hr⟩ := c.degree
  have h0 : atIndex R 0 = 9 ∨ atIndex R 0 = 18 ∨ atIndex R 0 = 27 := by omega
  exact FourHigher.small (atIndex R) (atIndex (product R)) R.natDegree hl hr h0
    (fun j hj => by simp [atIndex,hj]) (FourLists.high R)
    (by simpa using c.sum_zero) (coefficients R) (c.bound (k:=30) (by omega))
    (c.budget (M:=333583) (by omega))

private theorem fourth_lower (N t : ℕ) (ht : t < 188743680)
    (hn : N < t + 333577) : FixedDecision N t := by
  apply sufficient
  intro F G hF ho ha hne
  obtain ⟨R,c⟩ := FourConcentration.make ha hne (by omega)
  have hh := c.diff
  have hp := c.pos
  have he := c.mult
  obtain ⟨hl,hr⟩ := c.degree
  have h0 : atIndex R 0 = 9 ∨ atIndex R 0 = 18 ∨
      atIndex R 0 = 27 ∨ atIndex R 0 = 36 := by omega
  exact FourHigher.large (atIndex R) (atIndex (product R)) R.natDegree hl hr h0
    (fun j hj => by simp [atIndex,hj]) (FourLists.high R)
    (by simpa using c.sum_zero) (coefficients R) (c.bound (k:=40) (by omega))
    (c.budget (M:=333576) (by omega))

theorem third (N t : ℕ) (hl : 113246208 ≤ t) (ht : t < 150994944) :
    FixedDecision N t ↔ N < t + 333584 := by
  refine ⟨?_,third_lower N t ht⟩
  intro hd
  by_contra! hn
  exact failure N t (fun i j k l => FourHigherFixed.small_four i j k l N t hl hn) hd

theorem fourth (N t : ℕ) (hl : 150994944 ≤ t) (ht : t < 188743680) :
    FixedDecision N t ↔ N < t + 333577 := by
  refine ⟨?_,fourth_lower N t ht⟩
  intro hd
  by_contra! hn
  exact failure N t (fun i j k l => FourHigherFixed.large_four i j k l N t hl hn) hd

#print axioms low
#print axioms middle
#print axioms third
#print axioms fourth

end FourFixedRanges
