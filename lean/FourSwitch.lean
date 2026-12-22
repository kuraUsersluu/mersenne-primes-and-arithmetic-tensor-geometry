import FourSmall
import FourLarge
import FourNonadaptive
import FourThreshold

/-!
# The benefit of choosing the last order adaptively

The size is t+346232, with the residue of the count given in advance.
The fourth choice depends only on the answer to the first query.
-/

open PowerMoments FourFixed FourRoots MixedMoments Polynomial
namespace FourSwitch

def strategy : Strategy :=
  ⟨6,fun _ => 4,fun _ _ => 5,fun a _ _ => if a < 2^43 then 2 else 3⟩

theorem responses (xs : Data) :
    replies strategy xs = (moment xs 7, moment xs 5, moment xs 6,
      if moment xs 7 < 2^43 then moment xs 3 else moment xs 4) := by
  by_cases h : moment xs 7 < 2^43
  · rw [if_pos h]
    change (_,_,_,moment xs (((if moment xs 7 < 2^43 then 2 else 3 : Fin 7)).val+1)) = _
    rw [if_pos h]
    rfl
  · rw [if_neg h]
    change (_,_,_,moment xs (((if moment xs 7 < 2^43 then 2 else 3 : Fin 7)).val+1)) = _
    rw [if_neg h]
    rfl

theorem compare {xs ys : Data} (hx : moment xs 0 = ones xs + 346232)
    (ht : ones xs < 113246208) (hs : moment xs 0 = moment ys 0)
    (hr : ones xs % 36 = ones ys % 36)
    (he : replies strategy xs = replies strategy ys) :
    ones xs = ones ys := by
  simp only [responses,Prod.mk.injEq] at he
  obtain ⟨h7,h5,h6,hl⟩ := he
  rw [← h7] at hl
  by_cases hc : moment xs 7 < 2^43
  · rw [if_pos hc,if_pos hc] at hl
    obtain ⟨hd,ha⟩ := FourSmall.low xs hc
    have hy := (FourSmall.low ys (by omega)).1
    let f := record xs - record ys
    have e0 : f.eval 0 = (ones xs:ℤ) - ones ys := by rw [eval_sub,sample_zero,sample_zero]
    have eq (i : ℕ) (hi : moment xs i = moment ys i) : f.eval (2^i) = 0 := by
      rw [eval_sub,sample,sample,hi,sub_self]
    have hm := mass ys 2 (by decide)
    have hn := mass xs 2 (by decide)
    have hk := mass ys 5 (by decide)
    have h := FourSmall.small (f:=f) (natDegree_sub_le_of_le hd hy)
      (by omega) (by omega) (eq 0 hs) (eq 3 hl) (eq 5 h5) (eq 6 h6)
      (eq 7 h7) (by rw [at_sub]; omega) (by rw [at_sub]; omega)
    omega
  · rw [if_neg hc,if_neg hc] at hl
    exact FourLarge.high ⟨hs,hr,hl,h5,h6,h7⟩ hx ht (by omega)

theorem adaptive (t : ℕ) (ht : t < 113246208) :
    Determines (t+346232) (fun u => u = t) := by
  refine ⟨fun _ => strategy, fun r a =>
    ∃ ys : Data, moment ys 0 = t+346232 ∧ ones ys = t ∧
       ones ys % 36 = r ∧ replies strategy ys = a, ?_⟩
  intro xs hx
  apply propext
  constructor
  · rintro ⟨ys,hy,ho,hr,he⟩
    exact (compare (by omega : moment ys 0 = ones ys + 346232) (by omega)
      (hy.trans hx.symm) hr he).symm.trans ho
  · intro h
    exact ⟨xs,hx,h,rfl,rfl⟩

/-- The four orders may depend on the residue but not on any reply. -/
def FixedDecision (N t : ℕ) : Prop :=
  ∃ (i j k l : ℕ → Fin 7) (read : ℕ → ℕ × ℕ × ℕ × ℕ → Prop),
    ∀ xs : Data, moment xs 0 = N →
      let r := ones xs % 36
      read r (replies (FourNonadaptive.fixed (i r) (j r) (k r) (l r)) xs) = (ones xs = t)

theorem fixed_threshold (N t : ℕ) (hl : 37748736 ≤ t) (hu : t < 113246208) :
    FixedDecision N t ↔ N < t + 346232 := by
  constructor
  · rintro ⟨i,j,k,l,read,hs⟩
    by_contra! hn
    let r := t % 36
    obtain ⟨xs,ys,hx,hy,ho,hlt,hr,he⟩ :=
      FourNonadaptive.fixed_four (i r) (j r) (k r) (l r) N t hl hn
    have ax := hs xs hx
    have ay := hs ys hy
    dsimp only at ax ay
    rw [ho] at ax
    rw [← hr, ho] at ay
    have : (t = t) = (ones ys = t) := ax.symm.trans ((congrArg (read r) he).trans ay)
    exact (ne_of_lt hlt) (this.mp rfl)
  · intro hn
    refine ⟨fun _ => 3,fun _ => 4,fun _ => 5,fun _ => 6,fun r a =>
      ∃ ys : Data, moment ys 0 = N ∧ ones ys = t ∧
        ones ys % 36 = r ∧ replies FourFixed.fixed ys = a, ?_⟩
    intro xs hx
    apply propext
    constructor
    · rintro ⟨ys,hy,ho,hr,he⟩
      change replies FourFixed.fixed ys = replies FourFixed.fixed xs at he
      simp only [FourFixed.fixed_orders,Prod.mk.injEq] at he
      have ha : Agree ys xs := ⟨hy.trans hx.symm,hr,he.1,he.2.1,he.2.2.1,he.2.2.2⟩
      by_contra hne
      have := (FourLarge.rigid ha (by omega) (by omega) (by omega)).2.1
      omega
    · intro h
      exact ⟨xs,hx,h,rfl,rfl⟩

theorem separation (t : ℕ) (hl : 37748736 ≤ t) (hu : t < 113246208) :
    Determines (t+346232) (fun u => u = t) ∧ ¬ FixedDecision (t+346232) t :=
  ⟨adaptive t hu, fun h => (lt_irrefl _) ((fixed_threshold _ _ hl hu).mp h)⟩

#print axioms fixed_threshold
#print axioms responses
#print axioms compare
#print axioms adaptive
#print axioms separation
end FourSwitch
