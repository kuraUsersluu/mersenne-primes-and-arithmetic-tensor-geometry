import SignedOptimum

/-!
# Equal reference counts and small integer errors

The first list contains all positions. The second omits the positions set
to zero. At the same reference count the two subtractions cancel. The
first result turns a one-sided maximum into a two-sided error test. The
last result uses the same integer z at every omitted position.
-/
namespace SignedOptimum

theorem perm_choice {xs ys : List Entry} (hp : xs.Perm ys) {k : Nat} {x : Int}
    (h : Choice xs k x) : Choice ys k x := by
  induction hp generalizing k x with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | interval ha hb hc => exact Choice.interval ha hb (ih hc)
    | reference hc => exact Choice.reference (ih hc)
  | swap a b es =>
    cases h with
    | @interval _ _ k u r ha hb hc =>
      cases hc with
      | @interval _ _ _ v x hf hg hd =>
        rw [Int.add_left_comm]
        exact Choice.interval hf hg (Choice.interval ha hb hd)
      | reference hd =>
        rw [Int.add_left_comm]
        exact Choice.reference (Choice.interval ha hb hd)
    | reference hc =>
      cases hc with
      | interval hf hg hd =>
        rw [Int.add_left_comm]
        exact Choice.interval hf hg (Choice.reference hd)
      | reference hd =>
        rw [Int.add_left_comm]
        exact Choice.reference (Choice.reference hd)
  | trans _ _ ih it => exact it (ih h)

private theorem perm_start {es : List Entry} {e : Entry} (he : e ∈ es) :
    ∃ ys : List Entry, es.Perm (e::ys) := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl|ht
    · exact ⟨es,List.Perm.refl _⟩
    obtain ⟨ys,hp⟩ := ih ht
    exact ⟨a::ys,(hp.cons a).trans (.swap _ _ _)⟩

private theorem valid_perm {xs ys : List Entry} (hp : xs.Perm ys)
    (hx : ∀ e ∈ xs, Valid e) : ∀ e ∈ ys, Valid e :=
  fun e he => hx e (hp.mem_iff.mpr he)

private theorem release {xs : List Entry} {k : Nat} {x : Int}
    (hv : ∀ e ∈ xs, Valid e) (h : Choice xs (k+1) x) :
    ∃ a : Int, Choice xs k a ∧ x-1 ≤ a ∧ a ≤ x+1 := by
  induction xs generalizing x with
  | nil => cases h
  | cons e es ih =>
    have he := hv e (by simp)
    unfold Valid at he
    cases h with
    | @interval _ _ _ u _ ha hb hc =>
      obtain ⟨a,ha',hl,hh⟩ := ih (fun f hf => hv f (by simp [hf])) hc
      exact ⟨u+a,Choice.interval ha hb ha',by omega,by omega⟩
    | reference hc =>
      refine ⟨_,Choice.interval (a:=e.lo) (Int.le_refl _) he.1 hc,by omega,by omega⟩

/-- A position at which both nonreference weights are possible, or all
weights agree, prevents a jump from -1 to 1 with no intermediate value. -/
def flexible (xs : List Entry) : Prop :=
  ∃ e ∈ xs, e.lo < e.hi ∨ (e.lo = e.hi ∧ e.lo = e.beta)

private theorem adjust {xs : List Entry} {k : Nat} {x : Int}
    (hv : ∀ e ∈ xs, Valid e) (hf : flexible xs) (h : Choice xs (k+1) x) :
    Choice xs (k+1) (x+1) ∨ (∃ a : Int, Choice xs k a ∧ a ≤ x) := by
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨ys,hp⟩ := perm_start he
  have hb := hv e he
  unfold Valid at hb
  have ht (f) (hg : f ∈ ys) := valid_perm hp hv f (by simp [hg])
  have h' := perm_choice hp h
  generalize hx : k+1 = m at h'
  cases h' with
  | @reference _ _ j u hc =>
    have : j = k := by omega
    subst j
    exact Or.inr ⟨_,perm_choice hp.symm
      (Choice.interval (a:=e.lo) (Int.le_refl _) hb.1 hc),by omega⟩
  | @interval _ _ j w u hl hu hc =>
    subst m
    by_cases ha : w < e.hi
    · left
      apply perm_choice hp.symm
      rw [Int.add_right_comm]
      exact Choice.interval (a:=w+1) (by omega) (by omega) hc
    obtain ⟨a,ha',hb',hc'⟩ := release ht hc
    by_cases heq : a ≤ u
    · exact Or.inr ⟨_,perm_choice hp.symm (Choice.interval hl hu ha'),by omega⟩
    rcases hf with hf|hf
    · exact Or.inr ⟨_,perm_choice hp.symm
        (Choice.interval (a:=e.lo) (Int.le_refl _) hb.1 ha'),by omega⟩
    · left
      apply perm_choice hp.symm
      rw [show w+u+1 = e.beta+a by omega]
      exact Choice.reference ha'

def sumLo (xs : List Entry) := (xs.map Entry.lo).sum
def sumHi (xs : List Entry) := (xs.map Entry.hi).sum

private theorem endpoints (xs : List Entry) (h : ∀ e ∈ xs, Valid e) :
    sumLo xs ≤ sumHi xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    have h1 := (h e (by simp)).1
    have h2 := ih (fun f hf => h f (by simp [hf]))
    simp only [sumLo,sumHi,List.map_cons,List.sum_cons] at *
    omega

theorem zero_choices {xs : List Entry} (hv : ∀ e ∈ xs, Valid e) (x : Int) :
    Choice xs 0 x ↔ sumLo xs ≤ x ∧ x ≤ sumHi xs := by
  induction xs generalizing x with
  | nil =>
    simp only [sumLo,sumHi,List.map_nil,List.sum_nil]
    constructor
    · intro h
      cases h
      omega
    · intro h
      rw [show x = 0 by omega]
      exact Choice.nil
  | cons e es ih =>
    have he := (hv e (by simp)).1
    have h (f) (hf : f ∈ es) := hv f (by simp [hf])
    have ht := endpoints es h
    have hl : sumLo (e::es) = e.lo+sumLo es := by simp [sumLo]
    have hh : sumHi (e::es) = e.hi+sumHi es := by simp [sumHi]
    rw [hl,hh]
    constructor
    · intro hc
      cases hc with
      | interval ha hb hd =>
        have := (ih h _).mp hd
        omega
    · intro hb
      let a := max e.lo (x - sumHi es)
      have hlo : e.lo ≤ a := by unfold a; omega
      have hhi : a ≤ e.hi := by unfold a; omega
      have hc := (ih h (x-a)).mpr (by unfold a; omega)
      simpa only [show a+(x-a) = x by omega] using
        (show Choice (e::es) 0 (a+(x-a)) from Choice.interval hlo hhi hc)


/-- From a pair whose difference meets the lower endpoint, obtain a
possibly different pair with difference in the whole error interval. -/
theorem crossing {xs ys : List Entry} {E : Int}
    (hv : ∀ e ∈ xs, Valid e) (hw : ∀ e ∈ ys, Valid e)
    (hs : sumLo ys ≤ sumLo xs) (hE : 0 ≤ E) (hf : 0 < E ∨ flexible xs)
    {k : Nat} {x y : Int} (hx : Choice xs k x) (hy : Choice ys k y)
    (hm : -(2*E) ≤ y-x) :
    ∃ (i : Nat) (a b : Int), Choice xs i a ∧ Choice ys i b ∧
      -(2*E) ≤ b-a ∧ b-a ≤ 2*E := by
  induction k generalizing x y with
  | zero =>
    have hh := (zero_choices hv x).mp hx
    have hh' := (zero_choices hw y).mp hy
    refine ⟨0,x,min x y,hx,(zero_choices hw _).mpr (by omega),by omega,by omega⟩
  | succ k ih =>
    by_cases h : y-x ≤ 2*E
    · exact ⟨k+1,x,y,hx,hy,hm,h⟩
    obtain ⟨a,ha,ha1,ha2⟩ := release hv hx
    obtain ⟨b,hb,hb1,hb2⟩ := release hw hy
    by_cases h' : -(2*E) ≤ b-a
    · exact ih ha hb h'
    have hc := adjust hv (hf.resolve_left (by omega)) hx
    rcases hc with hu|⟨u,hu,hua⟩
    · exact ⟨k+1,x+1,y,hu,hy,by omega,by omega⟩
    · exact ih hu hb (by omega)

def width (xs : List Entry) (z : Int) := upper z xs - lower z xs

/-- The leftmost minimum of the total width at these three integers. -/
def best (xs : List Entry) : Int :=
  if width xs (-1) ≤ width xs 0 then -1
  else if width xs 0 ≤ width xs 1 then 0 else 1

theorem best_range (xs : List Entry) : -1 ≤ best xs ∧ best xs ≤ 1 := by
  unfold best
  split <;> first | omega | (split <;> omega)

theorem convex (xs : List Entry) :
    2*width xs 0 ≤ width xs (-1)+width xs 1 := by
  induction xs with
  | nil => decide
  | cons e xs ih =>
    have h1 : 2*max e.hi (e.beta-0) ≤
        max e.hi (e.beta- -1) + max e.hi (e.beta-1) := by omega
    have h2 : min e.lo (e.beta- -1) + min e.lo (e.beta-1) ≤
        2*min e.lo (e.beta-0) := by omega
    simp only [width,upper,lower] at *
    omega

private theorem upper_perm (z : Int) {xs ys : List Entry} (hp : xs.Perm ys) :
    upper z xs = upper z ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [upper,ih]
  | swap => simp only [upper]; omega
  | trans _ _ ih it => exact ih.trans it

theorem common_minimum {xs ys : List Entry} {e : Entry} (hp : xs.Perm (e::ys))
    {z : Int} (hl : -1 ≤ z) (hh : z ≤ 1) :
    bound xs ys (best xs) ≤ bound xs ys z := by
  have h : ∀ w, bound xs ys w = width xs w - max e.hi (e.beta-w) := by
    intro w
    unfold bound width
    rw [upper_perm w hp,upper]
    omega
  rw [h,h]
  have hv := convex xs
  have h1 : max e.hi (e.beta - -1) ≥ max e.hi (e.beta - 0) ∧
      max e.hi (e.beta - -1) ≤ max e.hi (e.beta - 0) + 1 := by omega
  have h2 : max e.hi (e.beta - 0) ≥ max e.hi (e.beta - 1) ∧
      max e.hi (e.beta - 0) ≤ max e.hi (e.beta - 1) + 1 := by omega
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl|rfl|rfl <;>
    unfold best <;> split <;> first | omega | (split <;> omega)

/-- Keep the reference count fixed when comparing with targets having
a nonempty set of zeros. The list js contains the omitted positions. -/
def EqualCounts (xs : List Entry) (E : Int) : Prop :=
  ∀ (js ys : List Entry), js ≠ [] → xs.Perm (js ++ ys) →
    ∀ (k : Nat) (x y : Int), Choice xs k x → Choice ys k y →
      2*E < x-y ∨ 2*E < y-x

def Test (xs : List Entry) (E z : Int) : Prop :=
  ∀ e ∈ xs, width xs z + 2*E < max e.hi (e.beta-z)

private theorem width_nonneg {xs : List Entry} (hv : ∀ e ∈ xs, Valid e) (z : Int) :
    0 ≤ width xs z := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    have he := (hv e (by simp)).1
    have ht := ih (fun f hf => hv f (by simp [hf]))
    unfold width at *
    rw [upper,lower]
    omega

private theorem upper_add (xs ys : List Entry) (z : Int) :
    upper z (xs++ys) = upper z xs + upper z ys := by
  induction xs with
  | nil => simp [upper]
  | cons e xs ih => simp only [List.cons_append,upper,ih,Int.add_assoc]

private theorem upper_gt {xs js : List Entry} {E z : Int} (h : Test xs E z)
    (hn : 0 ≤ width xs z + 2*E) (hp : ∀ e ∈ js, e ∈ xs) (hj : js ≠ []) :
    width xs z + 2*E < upper z js := by
  induction js with
  | nil => contradiction
  | cons e js ih =>
    have he := h e (hp e (by simp))
    rw [upper]
    by_cases h0 : js = []
    · rw [h0,upper]
      omega
    have hg := ih (fun f hf => hp f (by simp [hf])) h0
    omega


theorem enough {xs : List Entry} {E z : Int} (hv : ∀ e ∈ xs, Valid e)
    (hE : 0 ≤ E) (h : Test xs E z) : EqualCounts xs E := by
  intro js ys hj hp k x y hx hy
  have hw := width_nonneg hv z
  have hu := upper_gt h (by omega) (fun f hf => hp.mem_iff.mpr (by simp [hf])) hj
  have hc := weak_duality hx hy z
  have h1 := upper_perm z hp
  rw [upper_add] at h1
  unfold width at hu
  unfold bound at hc
  omega

private theorem perm_sum {x y : List Int} (hp : x.Perm y) : x.sum = y.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih it => exact ih.trans it

theorem necessary {xs : List Entry} {E : Int}
    (hv : ∀ e ∈ xs, Valid e) (hn : ∀ e ∈ xs, 0 ≤ e.lo)
    (hE : 0 ≤ E) (hf : 0 < E ∨ flexible xs) (ht : EqualCounts xs E) :
    Test xs E (best xs) := by
  intro e he
  obtain ⟨ys,hp⟩ := perm_start he
  have hw (f) (hg : f ∈ ys) := valid_perm hp hv f (by simp [hg])
  obtain ⟨z,k,x,y,hz1,hz2,hx,hy,hz⟩ := optimum xs ys hv hw
  have hd := common_minimum hp hz1 hz2
  have hu := upper_perm (best xs) hp
  rw [upper] at hu
  have hl : sumLo ys ≤ sumLo xs := by
    have hb := perm_sum (hp.map Entry.lo)
    have ha := hn e he
    simp only [List.map_cons,List.sum_cons] at hb
    unfold sumLo
    omega
  have hsep : y-x < -(2*E) := by
    apply Classical.byContradiction
    intro hm
    obtain ⟨i,a,b,ha,hb,hl',hh'⟩ := crossing hv hw hl hE hf hx hy (by omega)
    have := ht [e] ys (by simp) hp i a b ha hb
    omega
  unfold width
  unfold bound at hd hz
  omega

theorem equal_iff {xs : List Entry} {E : Int}
    (hv : ∀ e ∈ xs, Valid e) (hn : ∀ e ∈ xs, 0 ≤ e.lo)
    (hE : 0 ≤ E) (hf : 0 < E ∨ flexible xs) :
    EqualCounts xs E ↔ Test xs E (best xs) :=
  ⟨necessary hv hn hE hf,enough hv hE⟩

theorem nonreference {xs : List Entry} {E : Int}
    (hv : ∀ e ∈ xs, Valid e) (hn : ∀ e ∈ xs, 0 ≤ e.lo)
    (ht : EqualCounts xs E) : ∀ e ∈ xs, 2*E+1 ≤ e.lo := by
  intro e he
  obtain ⟨ys,hp⟩ := perm_start he
  have hw (f) (hg : f ∈ ys) := valid_perm hp hv f (by simp [hg])
  have hy := (zero_choices hw _).mpr ⟨Int.le_refl _,endpoints ys hw⟩
  have hx := perm_choice hp.symm (Choice.interval (Int.le_refl e.lo) (hv e he).1 hy)
  have := ht [e] ys (by simp) hp 0 _ _ hx hy
  have := hn e he
  omega

theorem missed_upper {xs js ys : List Entry} {E z : Int}
    (hv : ∀ e ∈ xs, Valid e) (hE : 0 ≤ E) (h : Test xs E z)
    (hj : js ≠ []) (hp : xs.Perm (js ++ ys)) :
    upper z ys + 2*E < lower z xs := by
  have hw := width_nonneg hv z
  have hu := upper_gt h (by omega) (fun f hf => hp.mem_iff.mpr (by simp [hf])) hj
  have h1 := upper_perm z hp
  rw [upper_add] at h1
  unfold width at hu
  omega

#print axioms missed_upper
#print axioms perm_choice
#print axioms zero_choices
#print axioms crossing
#print axioms best_range
#print axioms convex
#print axioms common_minimum
#print axioms enough
#print axioms equal_iff
#print axioms nonreference

end SignedOptimum
