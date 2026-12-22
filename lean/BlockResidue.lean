import Std

/-!
Zero detection from a block residue. The common denominator L permits
integer arithmetic throughout. At one coordinate w=L/r and a is the
multiplicity of the selected symbol. The signed block sum B subtracts P
for each reference class. Multiplicities of zero are always zero.
-/

namespace BlockResidue

structure Entry where
  r : Int
  w : Int
  a : Int
  isZero : Bool
  reference : Bool

def admissible (M P L : Int) (e : Entry) : Prop :=
  0 < e.r ∧ e.r ≤ M ∧ 0 < e.w ∧ e.r*e.w = L ∧
  (if e.isZero then e.a = 0 ∧ e.reference = false
    else e.a = P/e.r ∨ e.a = P/e.r+1)

def W : List Entry → Int
  | [] => 0
  | e::es => e.w + W es

def lost : List Entry → Int
  | [] => 0
  | e::es => (if e.isZero then e.w else 0) + lost es

def B (P : Int) : List Entry → Int
  | [] => 0
  | e::es => e.a - (if e.reference then P else 0) + B P es

def refs : List Entry → Int
  | [] => 0
  | e::es => (if e.reference then 1 else 0) + refs es

private theorem rounding {M P L : Int} (hL : 0 < L)
    (e : Entry) (he : admissible M P L e) :
    -L ≤ e.a * L - P*(e.w - if e.isZero then e.w else 0) ∧
    e.a * L - P*(e.w - if e.isZero then e.w else 0) ≤ L := by
  obtain ⟨hr,_,hw,hl,ha⟩ := he
  cases h : e.isZero with
  | true => simp [h] at ha; simp [ha.1]; omega
  | false =>
    simp [h] at ha
    have h1 := Int.emod_nonneg P (by omega : e.r ≠ 0)
    have h2 := Int.emod_lt_of_pos P hr
    have h3 := Int.emod_add_mul_ediv P e.r
    have hh : -e.r ≤ e.a*e.r-P ∧ e.a*e.r-P ≤ e.r := by
      rcases ha with ha|ha
      · rw [ha,Int.mul_comm]; omega
      · rw [ha,Int.add_mul,Int.one_mul,Int.mul_comm]; omega
    have hh1 := Int.mul_le_mul_of_nonneg_right hh.1 (by omega : 0 ≤ e.w)
    have hh2 := Int.mul_le_mul_of_nonneg_right hh.2 (by omega : 0 ≤ e.w)
    rw [Int.neg_mul,Int.sub_mul,Int.mul_assoc,hl] at hh1
    rw [Int.sub_mul,Int.mul_assoc,hl] at hh2
    simpa using And.intro hh1 hh2

private def charged : List Entry → Int
  | [] => 0
  | e::es => (if e.isZero then 0 else 1) + charged es

private theorem charged_le (es : List Entry) :
    charged es ≤ es.length ∧ (es.any Entry.isZero = true → charged es < es.length) := by
  induction es with
  | nil => simp [charged]
  | cons e es ih =>
    rw [charged, List.length_cons, List.any_cons, Int.natCast_add, Int.natCast_one]
    cases h : e.isZero with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ⟨by omega, fun hx => by have := ih.2 hx; omega⟩
    | true =>
      simp only [↓reduceIte, Bool.true_or, Int.zero_add]
      exact ⟨by omega, fun _ => by omega⟩

private theorem charged_bound {M P L : Int} (hL : 0 < L) (es : List Entry)
    (he : ∀ e ∈ es, admissible M P L e) :
    -(charged es)*L ≤ (B P es+refs es*P)*L - P*(W es - lost es) ∧
    (B P es+refs es*P)*L - P*(W es - lost es) ≤ charged es*L := by
  induction es with
  | nil => simp [B,refs,W,lost,charged]
  | cons e es ih =>
    specialize ih (fun a ha => he a (by simp [ha]))
    have hh := rounding hL e (he e (by simp))
    have eq : (B P (e::es)+refs (e::es)*P)*L - P*(W (e::es) - lost (e::es)) =
        (e.a * L - P*(e.w - if e.isZero then e.w else 0)) +
        ((B P es+refs es*P)*L - P*(W es - lost es)) := by
      rw [B,refs,W,lost]
      cases e.reference <;> simp <;> grind
    rw [eq,charged,Int.neg_mul,Int.add_mul]
    rw [Int.neg_mul] at ih
    cases hz : e.isZero with
    | false =>
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.one_mul] at hh ⊢
      omega
    | true =>
      have ha := (he e (by simp)).2.2.2.2
      rw [if_pos hz] at ha
      simpa [ha.1] using ih

theorem error_bound {M P L : Int} (hL : 0 < L) (es : List Entry)
    (he : ∀ e ∈ es, admissible M P L e) :
    -(es.length:Int)*L ≤ (B P es+refs es*P)*L - P*(W es - lost es) ∧
    (B P es+refs es*P)*L - P*(W es - lost es) ≤ es.length*L := by
  have hu := Int.mul_le_mul_of_nonneg_right (charged_le es).1 (Int.le_of_lt hL)
  have hh := charged_bound hL es he
  rw [Int.neg_mul] at hh ⊢
  omega

private theorem deficit {M P L : Int} (es : List Entry)
    (he : ∀ e ∈ es, admissible M P L e) :
    0 ≤ lost es ∧ lost es ≤ W es ∧
    (es.any Entry.isZero = false → lost es = 0) ∧
    (es.any Entry.isZero = true → L ≤ M*lost es) := by
  induction es with
  | nil => simp [lost,W]
  | cons e es ih =>
    specialize ih (fun a ha => he a (by simp [ha]))
    obtain ⟨hr,hm,hw,hl,_⟩ := he e (by simp)
    have ht := Int.mul_le_mul_of_nonneg_right hm (by omega : 0 ≤ e.w)
    have hu := Int.mul_nonneg (by omega : 0 ≤ M) ih.1
    cases h : e.isZero with
    | false =>
      simp only [lost,W,List.any_cons,h,Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, Int.zero_add]
      exact ⟨ih.1,by omega,ih.2.2⟩
    | true =>
      simp only [lost,W,List.any_cons,h,Bool.true_or,
        Bool.true_eq_false, ↓reduceIte, Int.mul_add]
      exact ⟨by omega,by omega,fun hh => hh.elim,fun _ => by omega⟩

/-- The distance of b/P - W/L from the nearest integer is at most 1/(2M).
The integer k ranges over all possible representatives of the residue. -/
def near (M P L b W : Int) := ∃ k : Int,
  -P*L ≤ 2*M*((b+k*P)*L - P*W) ∧ 2*M*((b+k*P)*L - P*W) ≤ P*L

private theorem detect {M P L b w t r : Int} (hm : 0 < M) (hP : 0 < P) (hL : 0 < L)
    (hl : L ≤ M*t) (ht : 2*t ≤ L)
    (he : -(P*L) < 2*M*((b+r*P)*L-P*(w-t)) ∧ 2*M*((b+r*P)*L-P*(w-t)) < P*L) :
    ¬near M P L b w := by
  rintro ⟨k,h1,h2⟩
  have hlo := Int.mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ P)
  have hpl := Int.mul_pos hP hL
  have hhi := Int.mul_le_mul_of_nonneg_left ht (by have h := Int.mul_pos hP hm; omega : 0 ≤ P*M)
  have id : 2*M*((b+r*P)*L-P*(w-t)) =
      2*M*((b+k*P)*L-P*w) + 2*(P*(M*t)) + 2*((r-k)*(P*M*L)) := by grind
  have h2' : (P*M)*(2*t) = 2*(P*(M*t)) := by ac_rfl
  have hpos := Int.mul_pos (Int.mul_pos hP hm) hL
  rw [Int.neg_mul] at h1
  by_cases hk : k ≤ r
  · have := Int.mul_nonneg (by omega : 0 ≤ r-k) (by omega : 0 ≤ P*M*L)
    omega
  · have := Int.mul_le_mul_of_nonneg_right (by omega : r-k ≤ -1) (by omega : 0 ≤ P*M*L)
    rw [Int.neg_mul, Int.one_mul] at this
    omega

theorem near_period (M P L b w k : Int) :
    near M P L (b + k*P) w ↔ near M P L b w := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨k+i,by simpa only [Int.add_mul, Int.add_assoc] using h⟩
  · rintro ⟨i,h⟩
    exact ⟨i-k,by rw [show b+k*P+(i-k)*P = b+i*P by grind]; exact h⟩

/-- Uniform stability under an additive integer error z in the block sum.
At equality in the size condition, a zero saves at least one rounding
error, so the strict rejection of that target is still justified. -/
theorem stable {M P L E : Int} (hM : 0 < M) (hP : 0 < P) (hL : 0 < L)
    (es : List Entry) (he : ∀ e ∈ es, admissible M P L e)
    (hc : 2 * W es ≤ L) (hp : 2*M*(es.length+E) ≤ P)
    (z : Int) (hz : -E ≤ z ∧ z ≤ E) :
    near M P L (B P es + z) (W es) ↔ es.any Entry.isZero = false := by
  have hd := deficit es he
  have hh := charged_bound hL es he
  rw [Int.neg_mul] at hh
  have hzl := Int.mul_le_mul_of_nonneg_right hz.1 (Int.le_of_lt hL)
  have hzu := Int.mul_le_mul_of_nonneg_right hz.2 (Int.le_of_lt hL)
  rw [Int.neg_mul] at hzl
  let s := (B P es + z + refs es*P)*L-P*(W es-lost es)
  have hz' : s = (B P es+refs es*P)*L-P*(W es-lost es) + z*L := by
    unfold s
    grind
  have hl : -((charged es + E)*L) ≤ s ∧ s ≤ (charged es + E)*L := by
    rw [Int.add_mul]
    omega
  have lo := Int.mul_le_mul_of_nonneg_left hl.1 (by omega : 0 ≤ 2*M)
  have hi := Int.mul_le_mul_of_nonneg_left hl.2 (by omega : 0 ≤ 2*M)
  rw [Int.mul_neg, ← Int.mul_assoc] at lo
  rw [← Int.mul_assoc] at hi
  cases hx : es.any Entry.isZero with
  | false =>
    have hz0 := hd.2.2.1 hx
    have hs := Int.mul_le_mul_of_nonneg_left
      (show charged es + E ≤ es.length + E by have := charged_le es; omega)
      (by omega : 0 ≤ 2*M)
    have hs' := Int.mul_le_mul_of_nonneg_right (Int.le_trans hs hp) (Int.le_of_lt hL)
    refine ⟨fun _ => rfl,fun _ => ⟨refs es,?_⟩⟩
    unfold s at lo hi
    rw [hz0, Int.sub_zero] at lo hi
    rw [Int.neg_mul]
    omega
  | true =>
    have hs := Int.mul_lt_mul_of_pos_left
      (show charged es + E < es.length + E by have := (charged_le es).2 hx; omega)
      (by omega : 0 < 2*M)
    have hs' := Int.mul_lt_mul_of_pos_right (Int.lt_of_lt_of_le hs hp) hL
    have hv : -(P*L) < 2*M*s ∧ 2*M*s < P*L := by omega
    have hn := detect hM hP hL (hd.2.2.2 hx) (by omega) hv
    simp [hn]

theorem exact {M P L : Int} (hM : 0 < M) (hP : 0 < P) (hL : 0 < L)
    (es : List Entry) (he : ∀ e ∈ es, admissible M P L e)
    (hc : 2 * W es ≤ L) (hp : 2*M*es.length ≤ P) :
    near M P L (B P es) (W es) ↔ es.any Entry.isZero = false := by
  simpa using stable (E := 0) hM hP hL es he hc (by simpa) 0 (by decide)

theorem criterion {M P L : Int} (hM : 0 < M) (hP : 0 < P) (hL : 0 < L)
    (es : List Entry) (he : ∀ e ∈ es, admissible M P L e)
    (hc : 2 * W es ≤ L) (hp : 16*M*es.length ≤ P) :
    near M P L (B P es) (W es) ↔ es.any Entry.isZero = false := by
  apply exact hM hP hL es he hc
  rw [Int.mul_assoc] at hp ⊢
  have := Int.mul_nonneg (Int.le_of_lt hM) (Int.natCast_nonneg es.length)
  omega

#print axioms error_bound
#print axioms near_period
#print axioms stable
#print axioms exact
#print axioms criterion
end BlockResidue
