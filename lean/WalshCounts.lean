import Std

/-!
The two Walsh identities in the recovery paper. A mask, an assignment,
and a row are represented by lists of bits. The sum is over the full cube
with counting measure. A positive assignment contributes 2^(d-|S|) to
its coefficient before normalization.
-/
namespace WalshCounts

abbrev Bits := List Bool

def signed : Bits → Bits → Int
  | s::ss, b::bs => (if s && b then -1 else 1) * signed ss bs
  | _, _ => 1

def inside : Bits → Bits → Bits → Bool
  | s::ss, a::as, b::bs => (!s || (a == b)) && inside ss as bs
  | _, _, _ => true

def supported : Bits → Bits → Bool
  | t::ts, s::ss => (!t || s) && supported ts ss
  | _, _ => true

def free : Bits → Nat
  | [] => 0
  | s::ss => if s then free ss else free ss + 1

def cube : Nat → (Bits → Int) → Int
  | 0, f => f []
  | d+1, f => cube d (fun y => f (false::y)) + cube d (fun y => f (true::y))

theorem linear (d : Nat) (f g : Bits → Int) (a b : Int) :
    cube d (fun y => a*f y+b*g y) = a*cube d f + b*cube d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [cube, cube, cube]
    rw [ih (fun y => f (false::y)) (fun y => g (false::y)),
        ih (fun y => f (true::y)) (fun y => g (true::y))]
    grind

theorem plus (d : Nat) (f g : Bits → Int) :
    cube d (fun y => f y+g y) = cube d f + cube d g := by
  simpa using linear d f g 1 1

theorem minus (d : Nat) (f : Bits → Int) :
    cube d (fun y => -f y) = -cube d f := by
  simpa using linear d f f (-1) 0

theorem zero (d : Nat) : cube d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cube, ih]

theorem free_count (s : Bits) : free s = s.length - s.count true := by
  have h (ss : Bits) : free ss + ss.count true = ss.length := by
    induction ss with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [free] <;> omega
  have := h s
  omega

def component (s a t y : Bits) : Int := if inside s a y then signed t y else 0

/-- This identity includes both the prescribed frequency and every
other frequency, with zero whenever t is not a submask of s. -/
theorem single (s a t : Bits) (ha : a.length = s.length) (ht : t.length = s.length) :
    cube s.length (component s a t) =
      if supported t s then 2^(free s) * signed t a else 0 := by
  induction s generalizing a t with
  | nil => cases a <;> cases t <;> simp_all [component,cube,inside,signed,supported,free]
  | cons b s ih =>
    cases a with
    | nil => simp at ha
    | cons a as =>
      cases t with
      | nil => simp at ht
      | cons t ts =>
        simp only [List.length_cons,Nat.succ.injEq] at ha ht
        have hh := ih as ts ha ht
        unfold component at hh
        rw [List.length_cons, cube]
        cases b <;> cases a <;> cases t <;>
          simp [component, inside, signed, supported, free, Int.pow_succ, zero,
            show ∀ y, (if inside s as y then -signed ts y else (0:Int)) =
              -component s as ts y by intro y; simp [component]; split <;> simp]
        all_goals
          simp only [minus, hh]
        all_goals
          cases supported ts s <;> simp <;> grind

private theorem self (s : Bits) : supported s s = true := by
  induction s with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [supported,ih]

/-- Sum of indicators of the selected assignments. The support assignments
are pairwise disjoint when they differ on the mask. -/
def column (s : Bits) : List Bits → Bits → Int
  | [], _ => 0
  | a::as, y => (if inside s a y then 1 else 0) + column s as y

/-- Two assignments differ at a bit selected by s. -/
def separate (s a b : Bits) : Prop := inside s a b = false

private theorem disjoint (s a b y : Bits) (hy : y.length = s.length)
    (h : separate s a b) (ha : inside s a y = true) : inside s b y = false := by
  unfold separate at h
  induction s generalizing a b y with
  | nil => simp [inside] at h
  | cons bit ss ih =>
    cases a with
    | nil => simp [inside] at h
    | cons a as =>
      cases b with
      | nil => simp [inside] at h
      | cons b bs =>
        cases y with
        | nil => simp at hy
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hy
          cases bit <;> cases a <;> cases b <;> cases y <;>
            simp [inside] at h ha ⊢
          all_goals exact ih as bs ys hy h ha

private theorem column_absent (s : Bits) (as : List Bits) (y : Bits)
    (h : ∀ a ∈ as, inside s a y = false) : column s as y = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [column, h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem binary (s : Bits) (as : List Bits) (h : as.Pairwise (separate s)) (y : Bits)
    (hy : y.length = s.length) :
    column s as y = 0 ∨ column s as y = 1 := by
  induction as with
  | nil => exact .inl rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    by_cases he : inside s a y = true
    · have hh : ∀ b ∈ as, inside s b y = false := fun b hb =>
        disjoint s a b y hy (h.1 b hb) he
      exact .inr (by rw [column, if_pos he, column_absent s as y hh, Int.add_zero])
    · rw [column, if_neg he, Int.zero_add]
      exact ih h.2

theorem normalization (s : Bits) (as : List Bits)
    (ha : ∀ a ∈ as, a.length = s.length ∧ signed s a = 1) :
    cube s.length (fun y => signed s y * column s as y) =
      2^(s.length-s.count true) * (as.length:Int) := by
  rw [← free_count]
  induction as with
  | nil => simp [column, zero]
  | cons a as ih =>
    have ⟨hl,hs⟩ := ha a (by simp)
    specialize ih (fun b hb => ha b (by simp [hb]))
    have hh := single s a s hl rfl
    rw [self, if_pos rfl, hs, Int.mul_one] at hh
    have he (y : Bits) : signed s y * column s (a::as) y =
        component s a s y + signed s y * column s as y := by
      rw [column, Int.mul_add, component]
      split <;> simp
    simp only [he]
    rw [plus, hh, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem outside (s t : Bits) (as : List Bits) (ht : t.length = s.length)
    (ha : ∀ a ∈ as, a.length = s.length) (hne : supported t s = false) :
    cube s.length (fun y => signed t y * column s as y) = 0 := by
  induction as with
  | nil => simp [column, zero]
  | cons a as ih =>
    specialize ih (fun b hb => ha b (by simp [hb]))
    have hh := single s a t (ha a (by simp)) ht
    rw [hne, if_neg (by decide)] at hh
    have he (y : Bits) : signed t y * column s (a::as) y =
        component s a t y + signed t y * column s as y := by
      rw [column, Int.mul_add, component]
      split <;> simp
    simp only [he]
    rw [plus, hh, ih, Int.zero_add]

#print axioms binary
#print axioms single
#print axioms normalization
#print axioms outside
end WalshCounts
