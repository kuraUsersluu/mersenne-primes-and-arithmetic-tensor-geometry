import Initial
/-!
# Exact reduction to a named list of outstanding tests

A block keeps two disjoint roles separate. Every exponent in ps is proved
to give a prime. Every hit outside ps must occur in rs. No primality or
compositeness assumption on rs enters the proof.
-/
namespace Screen
open Zhou Segments

def block (a n : Nat) (ps rs : List Nat) : Prop :=
  ∀ p, (a ≤ p ∧ p < a+n ∧ hit p = true) ↔
       p ∈ ps ∨ (p ∈ rs ∧ hit p = true)

private theorem survivor (a p : Nat) (ws : List Nat) (hp : hit p = true) :
    p ∈ keep a ws ↔ a ≤ p ∧ p < a+ws.length := by
  induction ws generalizing a with
  | nil => simp [keep]
  | cons d ds ih =>
    cases h : reject a d with
    | false =>
      rw [keep, if_neg (by simp [h]), List.mem_cons, ih, List.length_cons]
      omega
    | true =>
      have hn : p ≠ a := by
        rintro rfl
        simp [reject_sound h] at hp
      rw [keep, if_pos h, ih, List.length_cons]
      omega

theorem separate {a n : Nat} {ws xs ps rs : List Nat} (hn : ws.length = n)
    (hk : keep a ws = xs) (hf : xs ⊆ ps ++ rs) (hb : ps ++ rs ⊆ xs)
    (ht : ps.countP hit = ps.length) : block a n ps rs := by
  subst n
  subst xs
  intro p
  constructor
  · rintro ⟨hl,hu,h⟩
    have hx := hf ((survivor a p ws h).mpr ⟨hl,hu⟩)
    exact (List.mem_append.mp hx).imp_right (fun h' => ⟨h',h⟩)
  · intro h
    have hv : hit p = true := h.elim (List.countP_eq_length.mp ht p) And.right
    have hx := hb (List.mem_append.mpr (h.imp_right And.left))
    exact ⟨((survivor a p ws hv).mp hx).1, ((survivor a p ws hv).mp hx).2, hv⟩

theorem join {a n m : Nat} {p r p' r' : List Nat}
    (h : block a n p r) (h' : block (a+n) m p' r') :
    block a (n+m) (p++p') (r++r') := by
  intro i
  have hsplit : (a ≤ i ∧ i < a+(n+m) ∧ hit i = true) ↔
      (a ≤ i ∧ i < a+n ∧ hit i = true) ∨
      (a+n ≤ i ∧ i < a+n+m ∧ hit i = true) := by
    constructor
    · rintro ⟨hl,hu,hp⟩
      by_cases hi : i < a+n
      · exact Or.inl ⟨hl,hi,hp⟩
      · exact Or.inr ⟨by omega,by omega,hp⟩
    · rintro (⟨hl,hu,hp⟩|⟨hl,hu,hp⟩) <;> exact ⟨by omega,by omega,hp⟩
  rw [hsplit, h i, h' i, List.mem_append, List.mem_append]
  grind

theorem first {ps : List Nat}
    (h : ∀ p, (3 ≤ p ∧ p < 65536 ∧ hit p = true) ↔ p ∈ ps) :
    block 3 65534 ps [] := by
  intro p
  simp only [List.not_mem_nil, false_and, or_false, ← h p]
  have hn : hit p = true → p ≠ 65536 := by
    rintro hp rfl
    exact Bool.false_ne_true ((right_endpoint 3).symm.trans hp)
  constructor
  · rintro ⟨hl,hu,hp⟩
    have hne := hn hp
    exact ⟨hl,by omega,hp⟩
  · rintro ⟨hl,hu,hp⟩
    exact ⟨hl,by omega,hp⟩

/-- A linear check for an explicitly displayed list of remaining exponents. -/
def increasingFrom : Nat → List Nat → Bool
  | _, [] => true
  | a, p :: ps => decide (a < p) && increasingFrom p ps

theorem increasing {a : Nat} {rs : List Nat} (h : increasingFrom a rs = true) :
    (∀ p ∈ rs, a < p) ∧ rs.Pairwise (· < ·) := by
  induction rs generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb,hp⟩ := ih h.2
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.1
      · exact Nat.lt_trans h.1 (hb q hq)
    · exact List.pairwise_cons.mpr ⟨hb,hp⟩

theorem complete {a n : Nat} {ps rs : List Nat} (h : block a n ps rs)
    (hr : ∀ p ∈ rs, hit p = false) (p : Nat) :
    (a ≤ p ∧ p < a+n ∧ hit p = true) ↔ p ∈ ps := by
  rw [h p]
  refine or_iff_left ?_
  exact fun ⟨hp,hv⟩ => Bool.false_ne_true ((hr p hp).symm.trans hv)

#print axioms separate
#print axioms join
#print axioms first
#print axioms increasing
#print axioms complete
end Screen
