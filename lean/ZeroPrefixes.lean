import Std

/-!
Fixed query lists and zero prefixes. A list ps indexes the nonempty blocks.
The positions of block p are 0 through last p inclusive. Symbol zero is
distinguished, and the other symbols are numbered starting at one.
No probabilistic hypothesis is needed for the separation result.
-/
namespace ZeroPrefixes

abbrev Vector := Nat → Nat → Nat

def valid (ps : List Nat) (last : Nat → Nat) (r c : Vector) : Prop :=
  ∀ p ∈ ps, ∀ i, i ≤ last p → c p i ≤ r p i

def begins (ps : List Nat) (last len : Nat → Nat) (c : Vector) : Prop :=
  ∀ p ∈ ps, len p ≤ last p ∧ ∀ i, i ≤ last p → (c p i = 0 ↔ i < len p)

def marked (last : Nat → Nat) (c : Vector) (p : Nat) : Bool :=
  (List.range (last p + 1)).any (fun i => c p i == 0)

def H (ps : List Nat) (last : Nat → Nat) (c : Vector) := ps.countP (marked last c)

def localMatches (p : Nat) (is : List Nat) (x c : Vector) :=
  is.countP (fun i => c p i == x p i)

def response (ps : List Nat) (last : Nat → Nat) (x c : Vector) :=
  (ps.map (fun p => localMatches p (List.range (last p + 1)) x c)).sum

def determines (ps : List Nat) (last : Nat → Nat) (r : Vector) (queries : List Vector) : Prop :=
  ∀ c d, valid ps last r c → valid ps last r d →
    (∀ x ∈ queries, response ps last x c = response ps last x d) → H ps last c = H ps last d

/-- The comparison survives any simultaneous replacement at coordinates
where the targets already agree. -/
theorem change (ps : List Nat) (last : Nat → Nat) (c d c' d' x : Vector)
    (hc : ∀ p ∈ ps, ∀ i, i ≤ last p →
      (c p i = c' p i ∧ d p i = d' p i) ∨ (c p i = d p i ∧ c' p i = d' p i)) :
    response ps last x c + response ps last x d' = response ps last x d + response ps last x c' := by
  have localChange (p : Nat) (hp : p ∈ ps) (is : List Nat)
      (hi : ∀ i ∈ is, i ≤ last p) :
      localMatches p is x c + localMatches p is x d' =
        localMatches p is x d + localMatches p is x c' := by
    unfold localMatches
    induction is with
    | nil => rfl
    | cons i is ih =>
      specialize ih (fun j hj => hi j (by simp [hj]))
      rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons]
      rcases hc p hp i (hi i (by simp)) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;> omega
  have hlist (l : List Nat) (hl : ∀ p ∈ l, p ∈ ps) :
      response l last x c + response l last x d' = response l last x d + response l last x c' := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      specialize ih (fun q hq => hl q (by simp [hq]))
      have he := localChange p (hl p (by simp)) (List.range (last p+1))
        (fun i hi => Nat.le_of_lt_succ (List.mem_range.mp hi))
      simp only [response, List.map_cons, List.sum_cons] at ih ⊢
      omega
  exact hlist ps (fun _ h => h)

private def replace (last : Nat → Nat) (z a : Nat) (c : Vector) : Vector :=
  fun p i => if p=z then (if i<a then 1 else c p i) else if i=last p then 0 else c p i

private theorem replace_valid (ps : List Nat) (last : Nat → Nat) (r c : Vector)
    (z a : Nat) (hr : ∀ p ∈ ps, ∀ i, i ≤ last p → 1 ≤ r p i)
    (hc : valid ps last r c) : valid ps last r (replace last z a c) := by
  intro p hp i hi
  have := hr p hp i hi
  have := hc p hp i hi
  unfold replace
  split <;> split <;> omega

private theorem compare (ps : List Nat) (last a b : Nat → Nat) (r c d : Vector)
    (queries : List Vector)
    (hr : ∀ p ∈ ps, ∀ i, i ≤ last p → 1 ≤ r p i)
    (hc : valid ps last r c) (hd : valid ps last r d)
    (ha : begins ps last a c) (hb : begins ps last b d)
    (hl : ∀ p ∈ ps, c p (last p) = d p (last p))
    (hs : determines ps last r queries)
    (he : ∀ x ∈ queries, response ps last x c = response ps last x d) :
    ∀ z ∈ ps, b z ≤ a z := by
  intro z hz
  by_cases h : a z < b z
  · exfalso
    let c' := replace last z (a z) c
    let d' := replace last z (a z) d
    have hc' := replace_valid ps last r c z (a z) hr hc
    have hd' := replace_valid ps last r d z (a z) hr hd
    have hnew : ∀ x ∈ queries, response ps last x c' = response ps last x d' := by
      intro x hx
      have heq := change ps last c d c' d' x (by
        intro p hp i hi
        by_cases hpz : p=z
        · subst p
          by_cases hi' : i<a z
          · right
            have h1 := ((ha z hz).2 i hi).mpr hi'
            have h2 := ((hb z hz).2 i hi).mpr (by omega)
            simp [c',d',replace,h1,h2,hi']
          · left; simp [c',d',replace,hi']
        · by_cases hi' : i=last p
          · right; simp [c',d',replace,hpz,hi',hl p hp]
          · left; simp [c',d',replace,hpz,hi'])
      rw [he x hx] at heq
      exact (Nat.add_left_cancel heq).symm
    have hH : H ps last c' = H ps last d' := hs c' d' hc' hd' hnew
    have hevery : H ps last d' = ps.length := by
      apply List.countP_eq_length.mpr
      intro p hp
      apply List.any_eq_true.mpr
      by_cases hpz : p=z
      · subst p
        have := (hb z hz).1
        refine ⟨a z, List.mem_range.mpr (by omega), ?_⟩
        simp [d',replace,((hb z hz).2 (a z) (by omega)).mpr h]
      · exact ⟨last p, List.mem_range.mpr (by omega), by simp [d',replace,hpz]⟩
    have ha' := List.countP_eq_length.mp (hH.trans hevery) z hz
    obtain ⟨i,hi,hi'⟩ := List.any_eq_true.mp ha'
    have hi0 := Nat.le_of_lt_succ (List.mem_range.mp hi)
    by_cases hil : i<a z
    · simp [c',replace,hil] at hi'
    · simp [c',replace,hil,(ha z hz).2 i hi0] at hi'
  · omega

/-- Every list determining the number of marked blocks separates the
whole vector of prefix lengths on this family, regardless of the other
nonzero classes. The result even permits zero symbols in the queries. -/
theorem separation (ps : List Nat) (last a b : Nat → Nat) (r c d : Vector)
    (queries : List Vector)
    (hr : ∀ p ∈ ps, ∀ i, i ≤ last p → 1 ≤ r p i)
    (hc : valid ps last r c) (hd : valid ps last r d)
    (ha : begins ps last a c) (hb : begins ps last b d)
    (hl : ∀ p ∈ ps, c p (last p) = d p (last p))
    (hs : determines ps last r queries)
    (he : ∀ x ∈ queries, response ps last x c = response ps last x d) :
    ∀ z ∈ ps, a z = b z := by
  intro z hz
  have h1 := compare ps last a b r c d queries hr hc hd ha hb hl hs he z hz
  have h2 := compare ps last b a r d c queries hr hd hc hb ha (fun p hp => (hl p hp).symm)
    hs (fun x hx => (he x hx).symm) z hz
  omega

#print axioms change
#print axioms separation
end ZeroPrefixes
