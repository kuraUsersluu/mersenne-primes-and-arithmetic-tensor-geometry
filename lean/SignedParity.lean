import SignedOptimum

/-!
# The noiseless case with a single exceptional reference at every position

When all nonreference weights agree and the reference differs by one,
the sum records the number of high references minus the number of low
ones. Equal reference counts force this difference to change by an
even integer. A collision can always be witnessed by omitting one
position of even weight or two positions of odd weight.
-/
namespace SignedParity
open SignedOptimum

def Extreme (e : Entry) : Prop :=
  0 ≤ e.lo ∧ e.lo = e.hi ∧ (e.beta = e.lo + 1 ∨ e.beta = e.lo - 1)

def total : List Entry → Int
  | [] => 0
  | e::es => e.lo + total es

def light : List Entry → Nat
  | [] => 0
  | e::es => light es + if e.beta = e.lo-1 then 1 else 0

def heavy : List Entry → Nat
  | [] => 0
  | e::es => heavy es + if e.beta = e.lo+1 then 1 else 0

def Small (js : List Entry) : Prop :=
  (∃ e : Entry, js = [e] ∧ e.lo % 2 = 0) ∨
  (∃ a b : Entry, js = [a,b] ∧ a.lo % 2 = 1 ∧ b.lo % 2 = 1)

private theorem describe {es : List Entry} {k : Nat} {x : Int}
    (hv : ∀ e ∈ es, Extreme e) (h : Choice es k x) :
    ∃ l b : Nat, l ≤ light es ∧ b ≤ heavy es ∧ k = l+b ∧ x = total es + b - l := by
  induction h with
  | nil => exact ⟨0,0,Nat.le_refl _,Nat.le_refl _,rfl,rfl⟩
  | @interval e es k a x hlo hhi _ ih =>
    obtain ⟨l,b,hl,hb,hk,hx⟩ := ih (fun f hf => hv f (by simp [hf]))
    have he := (hv e (by simp)).2.1
    rw [light,heavy,total]
    refine ⟨l,b,?_,?_,hk,?_⟩ <;> omega
  | @reference e es k x _ ih =>
    obtain ⟨l,b,hl,hb,hk,hx⟩ := ih (fun f hf => hv f (by simp [hf]))
    rw [light,heavy,total]
    rcases (hv e (by simp)).2.2 with he|he
    · rw [if_pos he]
      refine ⟨l,b+1,?_,?_,?_,?_⟩ <;> omega
    · rw [if_pos he]
      refine ⟨l+1,b,?_,?_,?_,?_⟩ <;> omega

private theorem attain (es : List Entry) (hv : ∀ e ∈ es, Extreme e)
    (l b : Nat) (hl : l ≤ light es) (hb : b ≤ heavy es) :
    Choice es (l+b) (total es + b - l) := by
  induction es generalizing l b with
  | nil =>
    simp [light] at hl
    simp [heavy] at hb
    subst l b
    exact Choice.nil
  | cons e es ih =>
    obtain ⟨_,he,ht⟩ := hv e (by simp)
    have hv' (f) (hf : f ∈ es) := hv f (by simp [hf])
    rw [total]
    rw [light] at hl
    rw [heavy] at hb
    by_cases h : l ≤ light es ∧ b ≤ heavy es
    · have h' := Choice.interval (e := e) (Int.le_refl _) (Int.le_of_eq he)
        (ih hv' l b h.1 h.2)
      rw [show e.lo + total es + b - l = e.lo + (total es + b - l) by omega]
      exact h'
    rcases ht with ht|ht
    · rw [if_pos ht] at hb
      rw [if_neg (by omega : ¬e.beta = e.lo - 1)] at hl
      cases b with
      | zero => omega
      | succ b =>
        have h' := Choice.reference (e := e) (ih hv' l b (by omega) (by omega))
        rw [show e.lo + total es + (↑(b+1) : Int) - l = e.beta + (total es + b - l) by omega]
        exact h'
    · rw [if_pos ht] at hl
      rw [if_neg (by omega : ¬e.beta = e.lo + 1)] at hb
      cases l with
      | zero => omega
      | succ l =>
        have h' := Choice.reference (e := e) (ih hv' l b (by omega) (by omega))
        rw [show e.lo + total es + b - (↑(l+1) : Int) = e.beta + (total es + b - l) by omega,
            show l+1+b = l+b+1 by omega]
        exact h'

/-- The difference between the ordinary totals of the two lists must be
even. Half the difference can be supplied by matching low references in
the first list with high references in the second. -/
theorem parity {xs ys js : List Entry} (hx : ∀ e ∈ xs, Extreme e)
    (hy : ∀ e ∈ ys, Extreme e) (h : total xs = total ys + total js)
    (h0 : 0 ≤ total js) :
    (∃ (k : Nat) (x : Int), Choice xs k x ∧ Choice ys k x) ↔
      total js % 2 = 0 ∧ total js ≤ 2 * ((min (light xs) (heavy ys) : Nat) : Int) := by
  constructor
  · rintro ⟨k,x,hx',hy'⟩
    obtain ⟨l,b,hl,hb,hk,he⟩ := describe hx hx'
    obtain ⟨l',b',hl',hb',hk',he'⟩ := describe hy hy'
    omega
  · rintro ⟨he,hl⟩
    let n := (total js / 2).toNat
    have hn : 2 * (n : Int) = total js := by unfold n; omega
    have h₁ := attain xs hx n 0 (by omega) (Nat.zero_le _)
    have h₂ := attain ys hy 0 n (Nat.zero_le _) (by omega)
    rw [Nat.add_zero] at h₁
    rw [Nat.zero_add] at h₂
    refine ⟨n,_,h₁,?_⟩
    rw [show total xs + (↑(0 : Nat) : Int) - n = total ys + n - (↑(0 : Nat) : Int) by omega]
    exact h₂

/-- Test a proposed zero-free sum using the number of heavy references. -/
theorem feasible {xs : List Entry} {k : Nat} {x : Int} (hx : ∀ e ∈ xs, Extreme e) :
    Choice xs k x ↔ ∃ h : Nat, h ≤ k ∧ h ≤ heavy xs ∧ k-h ≤ light xs ∧
      x = total xs + 2*(h:Int) - k := by
  constructor
  · intro hc
    obtain ⟨l,b,hl,hb,hk,he⟩ := describe hx hc
    exact ⟨b,by omega,hb,by omega,by omega⟩
  · rintro ⟨b,hk,hb,hl,he⟩
    have hc := attain xs hx (k-b) b hl hb
    rw [show k-b+b=k by omega,show total xs + (b:Int) - (↑(k-b) : Int) = x by omega] at hc
    exact hc

private theorem total_append (xs ys : List Entry) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons e xs ih =>
    rw [List.cons_append,total,total,ih,Int.add_assoc]

private theorem total_perm {xs ys : List Entry} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem total_nonneg {xs : List Entry} (h : ∀ e ∈ xs, Extreme e) :
    0 ≤ total xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    rw [total]
    exact Int.add_nonneg (h e (by simp)).1 (ih (fun f hf => h f (by simp [hf])))

/-- The omitted positions js and the retained positions ys need not be
listed in their original order. Their multiplicities must be preserved. -/
theorem parity_perm {xs ys js : List Entry} (hx : ∀ e ∈ xs, Extreme e)
    (hp : xs.Perm (js ++ ys)) :
    (∃ (k : Nat) (x : Int), Choice xs k x ∧ Choice ys k x) ↔
      total js % 2 = 0 ∧ total js ≤ 2 * ((min (light xs) (heavy ys) : Nat) : Int) := by
  have hy (e) (he : e ∈ ys) := hx e (hp.mem_iff.mpr (List.mem_append_right js he))
  have hj (e) (he : e ∈ js) := hx e (hp.mem_iff.mpr (List.mem_append_left ys he))
  have heq : total xs = total ys + total js := by
    rw [total_perm hp,total_append, Int.add_comm]
  exact parity hx hy heq (total_nonneg hj)

private theorem heavy_append (xs ys : List Entry) : heavy ys ≤ heavy (xs ++ ys) := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    rw [List.cons_append,heavy]
    omega

private theorem small_even {js : List Entry} (h : Small js) :
    js ≠ [] ∧ total js % 2 = 0 := by
  rcases h with ⟨e,rfl,he⟩|⟨a,b,rfl,ha,hb⟩
  · simp [total,he]
  · simp [total]; omega

/-- If the first omitted weight is odd, there must be a second omitted
position. Use the latter alone if it is even, and the pair otherwise. -/
private theorem reduce {js : List Entry} (h : js ≠ []) (he : total js % 2 = 0) :
    ∃ ks rest : List Entry, Small ks ∧ js.Perm (ks ++ rest) := by
  cases js with
  | nil => contradiction
  | cons a js =>
    by_cases ha : a.lo % 2 = 0
    · exact ⟨[a],js,Or.inl ⟨a,rfl,ha⟩,List.Perm.refl _⟩
    cases js with
    | nil => simp [total,ha] at he
    | cons b rest =>
      by_cases hb : b.lo % 2 = 0
      · exact ⟨[b],a::rest,Or.inl ⟨b,rfl,hb⟩,List.Perm.swap b a rest⟩
      · exact ⟨[a,b],rest,Or.inr ⟨a,b,rfl,by omega,by omega⟩,List.Perm.refl _⟩

/-- A collision for some nonempty set of zeros is equivalent to the
stated inequality for one even or two odd nonreference weights. -/
theorem criterion {xs : List Entry} (hx : ∀ e ∈ xs, Extreme e) :
    (∃ (js ys : List Entry) (k : Nat) (x : Int), js ≠ [] ∧ xs.Perm (js ++ ys) ∧
      Choice xs k x ∧ Choice ys k x) ↔
    (∃ (js ys : List Entry), Small js ∧ xs.Perm (js ++ ys) ∧
      total js ≤ 2 * ((min (light xs) (heavy ys) : Nat) : Int)) := by
  constructor
  · rintro ⟨js,ys,k,x,hj,hp,hx',hy'⟩
    obtain ⟨he,hl⟩ := (parity_perm hx hp).mp ⟨k,x,hx',hy'⟩
    obtain ⟨ks,rest,hsmall,hp'⟩ := reduce hj he
    have hperm : xs.Perm (ks ++ (rest ++ ys)) := by
      rw [← List.append_assoc]
      exact hp.trans (hp'.append_right ys)
    have hn : 0 ≤ total rest := by
      apply total_nonneg
      intro e h
      exact hx e (hperm.mem_iff.mpr (List.mem_append_right ks (List.mem_append_left ys h)))
    have hle := heavy_append rest ys
    rw [total_perm hp',total_append] at hl
    exact ⟨ks,rest ++ ys,hsmall,hperm,by omega⟩
  · rintro ⟨js,ys,hsmall,hp,h⟩
    obtain ⟨hj,he⟩ := small_even hsmall
    obtain ⟨k,x,hx',hy'⟩ := (parity_perm hx hp).mpr ⟨he,h⟩
    exact ⟨js,ys,k,x,hj,hp,hx',hy'⟩

#print axioms feasible
#print axioms parity
#print axioms parity_perm
#print axioms criterion
end SignedParity
