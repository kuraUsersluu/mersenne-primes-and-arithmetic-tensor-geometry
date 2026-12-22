import Std

/-!
The disjoint coupling in the proposition on unions in
*Simultaneous multiplicative cosets on short intervals and avoidance of the
identity class*. A coordinate with probability a = n/d is a pair (n,d).
Each event is a predicate on bit vectors. We keep the common denominator,
the product of all d, to express the probability inequality over Nat.

The first theorem treats two possibly different families. The specialization
to one family gives 2 Pr(E ∈ F) + Pr(E₂ violates the cost bound) ≤ 2.
It applies to any test of the union, including the maximum of several costs.
-/

namespace UnionBound

abbrev Event := List Bool → Bool

def volume : List (Nat × Nat) → Nat
  | [] => 1
  | (_,d) :: w => d * volume w

/-- The numerator of the product probability on a Boolean cube. -/
def mass : List (Nat × Nat) → Event → Nat
  | [], F => if F [] then 1 else 0
  | (n,d) :: w, F =>
      (d - n) * mass w (fun x => F (false :: x)) +
      n * mass w (fun x => F (true :: x))

def doubled (w : List (Nat × Nat)) : List (Nat × Nat) :=
  w.map (fun p => (2 * p.1, p.2))

def union (x y : List Bool) : List Bool :=
  List.zipWith (fun a b => a || b) x y

variable {w : List (Nat × Nat)}

theorem volume_pos (hw : ∀ p ∈ w, 0 < p.2) : 0 < volume w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons p w ih =>
    exact Nat.mul_pos (hw p (by simp))
      (ih (fun x h => hw x (List.mem_cons_of_mem _ h)))

theorem complement (hw : ∀ p ∈ w, p.1 ≤ p.2) (F : Event) :
    mass w F + mass w (fun x => !(F x)) = volume w := by
  induction w generalizing F with
  | nil => cases h : F [] <;> simp [mass, volume, h]
  | cons p w ih =>
    obtain ⟨n,d⟩ := p
    have hnd : n ≤ d := hw (n,d) (by simp)
    have ht := fun x h => hw x (List.mem_cons_of_mem (n,d) h)
    have hoff := ih ht (fun x => F (false :: x))
    have hon := ih ht (fun x => F (true :: x))
    have h0 := congrArg (fun m => (d-n)*m) hoff
    have h1 := congrArg (fun m => n*m) hon
    have hv := congrArg (fun m => m * volume w) (Nat.sub_add_cancel hnd)
    simp only [Nat.mul_add, Nat.add_mul] at h0 h1 hv
    rw [mass, mass, volume]
    omega

/-- If the two marginal events force H on their union, the no-coordinate,
left-only and right-only branches have weights d-2n, n and n. -/
theorem twoFamilies (hw : ∀ p ∈ w, 2*p.1 ≤ p.2) (F G H : Event)
    (hc : ∀ x y, x.length = w.length → y.length = w.length →
                   F x = true → G y = true → H (union x y) = true) :
    mass w F + mass w G ≤ volume w + mass (doubled w) H := by
  induction w generalizing F G H with
  | nil =>
    have h := hc [] [] rfl rfl
    cases hf : F [] <;> cases hg : G [] <;> cases hh : H [] <;>
      simp [mass, volume, doubled, union, hf, hg, hh] at h ⊢
  | cons p w ih =>
    obtain ⟨n,d⟩ := p
    have hnd : 2*n ≤ d := hw (n,d) (by simp)
    have ht := fun x h => hw x (List.mem_cons_of_mem (n,d) h)
    have branch (a b : Bool) :
        mass w (fun x => F (a :: x)) + mass w (fun y => G (b :: y)) ≤
        volume w + mass (doubled w) (fun z => H ((a || b) :: z)) := by
      apply ih ht
      intro x y hx hy hf hg
      exact hc (a :: x) (b :: y) (by simp [hx]) (by simp [hy]) hf hg
    have h0 := Nat.mul_le_mul_left (d-2*n) (branch false false)
    have h1 := Nat.mul_le_mul_left n (branch true false)
    have h2 := Nat.mul_le_mul_left n (branch false true)
    have hsum := Nat.add_le_add (Nat.add_le_add h0 h1) h2
    have hleft (m : Nat) : (d-n)*m = (d-2*n)*m + n*m := by
      rw [← Nat.add_mul, show d-2*n+n = d-n by omega]
    have hright (m : Nat) : d*m = (d-2*n)*m + 2*n*m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hnd]
    rw [mass, mass, volume, doubled, List.map_cons, mass]
    rw [hleft, hleft, hright]
    simp only [Bool.false_or, Bool.true_or, Nat.mul_add] at hsum
    simp only [doubled, Nat.mul_assoc] at hsum ⊢
    omega

/-- For any common family, the possible excess over one half is
controlled by the probability of the union event at doubled density. -/
theorem familyBound (hw : ∀ p ∈ w, 2*p.1 ≤ p.2) (F H : Event)
    (hc : ∀ x y, x.length = w.length → y.length = w.length →
                   F x = true → F y = true → H (union x y) = true) :
    2 * mass w F + mass (doubled w) (fun x => !(H x)) ≤ 2 * volume w := by
  have hd : ∀ p ∈ doubled w, p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact hw x hx
  have hv : volume (doubled w) = volume w := by
    clear hw hd hc
    induction w with
    | nil => rfl
    | cons p w ih =>
      obtain ⟨n,d⟩ := p
      change d * volume (doubled w) = d * volume w
      rw [ih]
  have hu := twoFamilies hw F F H hc
  have he := complement hd H
  omega

/-- For an ordered list of candidate pairs (p,k), q = kp+1 and
the forbidden event has probability (2p+1)/q. -/
def candidateWeights (pairs : List (Nat × Nat)) : List (Nat × Nat) :=
  pairs.map (fun x => (2*x.1+1, x.2*x.1+1))

theorem candidateVolume_pos (pairs : List (Nat × Nat)) :
    0 < volume (candidateWeights pairs) := by
  apply volume_pos
  intro p hp
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  exact Nat.zero_lt_succ _

theorem candidateBound (pairs : List (Nat × Nat))
    (hsize : ∀ x ∈ pairs, 1 ≤ x.1 ∧ 6 ≤ x.2) (F H : Event)
    (hc : ∀ x y, x.length = pairs.length → y.length = pairs.length →
                   F x = true → F y = true → H (union x y) = true) :
    2 * mass (candidateWeights pairs) F +
      mass (doubled (candidateWeights pairs)) (fun x => !(H x)) ≤
      2 * volume (candidateWeights pairs) := by
  apply familyBound
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hp,hk⟩ := hsize x hx
    have h := Nat.mul_le_mul_right x.1 hk
    dsimp
    omega
  · simpa only [candidateWeights, List.length_map] using hc

#print axioms volume_pos
#print axioms complement
#print axioms twoFamilies
#print axioms familyBound
#print axioms candidateVolume_pos
#print axioms candidateBound

end UnionBound
