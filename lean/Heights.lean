import Std

/-!
# Two laws with exact constraints

This proves the finite convex argument for the sparse regime in
*Products of rational numbers of bounded height and the effect of deleting
entries*. A law with positive first absolute moment t is represented by the
point (I/t,D/t) and weight v = w t. The first coordinate is its cost, the
second its value. The two coordinates lie in a linearly ordered field.

The assumed supply of points is that each (s,0) with s ≥ 0 occurs. In
the paper all the variables can equal a single Bernoulli variable. The entropy
calculation for the Bernoulli laws and the limiting argument for tables
are outside this formalization.
-/

namespace Heights
open Lean.Grind Std

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable {α : Type}

private theorem least (xs : List α) (p : α → Prop) (f : α → F)
    (ex : ∃ x ∈ xs, p x) : ∃ x ∈ xs, p x ∧ ∀ y ∈ xs, p y → f x ≤ f y := by
  induction xs with
  | nil => simp at ex
  | cons x xs ih =>
    by_cases h : ∃ y ∈ xs, p y
    · obtain ⟨y, hy, py, lo⟩ := ih h
      by_cases better : p x ∧ f x ≤ f y
      · refine ⟨x, by simp, better.1, ?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with rfl | hz
        · grind
        · have := lo z hz pz
          grind
      · refine ⟨y, by simp [hy], py, ?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with rfl | hz
        · grind
        · exact lo z hz pz
    · obtain ⟨y, hy, py⟩ := ex
      rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨y, by simp, py, ?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with rfl | hz
        · grind
        · exact False.elim (h ⟨z, hz, pz⟩)
      · exact False.elim (h ⟨y, hy, py⟩)

def total (xs : List α) (w f : α → F) : F := (xs.map fun x => w x * f x).sum

private theorem centered (xs : List α) (w f : α → F) (z : F) :
    total xs w (fun x => f x - z) = total xs w f - (xs.map w).sum * z := by
  unfold total
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem tilt (xs : List α) (w f g : α → F) (s : F) :
    total xs w (fun x => g x - s * f x) = total xs w g - s * total xs w f := by
  unfold total
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

/-- If all signed values lie on the same side of zero, a zero weighted
sum forces equality at each point of positive weight. -/
private theorem nonpos (xs : List α) (w f : α → F)
    (hw : ∀ x ∈ xs, 0 < w x) (hf : ∀ x ∈ xs, f x ≤ 0) :
    total xs w f ≤ 0 ∧ (total xs w f = 0 → ∀ x ∈ xs, f x = 0) := by
  induction xs with
  | nil => simp only [total, List.map_nil, List.sum_nil, List.not_mem_nil]; grind
  | cons x xs ih =>
    have pos := hw x (by simp)
    have le := hf x (by simp)
    obtain ⟨tail, zero⟩ := ih (fun z hz => hw z (by simp [hz])) (fun z hz => hf z (by simp [hz]))
    have prod := OrderedRing.mul_le_mul_of_nonneg_left le (show 0 ≤ w x by grind)
    have eq : total (x :: xs) w f = w x * f x + total xs w f := by
      simp only [total, List.map_cons, List.sum_cons]
    constructor
    · grind
    · intro hs z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · apply Classical.byContradiction
        intro bad
        have := OrderedRing.mul_lt_mul_of_pos_left (show f z < 0 by grind) pos
        grind
      · exact zero (by grind) z hz

/-- A line bounding the values on the left of the mean must be attained
or exceeded somewhere to its right, including the mean itself. -/
private theorem right_point {xs : List α} {w f g : α → F}
    (hw : ∀ x ∈ xs, 0 < w x) (hf : total xs w f = 0) (hg : total xs w g = 0)
    (ne : xs ≠ []) (hleft : ∀ x ∈ xs, f x < 0 → g x ≤ 0) :
    ∃ y ∈ xs, 0 ≤ f y ∧ 0 ≤ g y := by
  apply Classical.byContradiction
  intro no
  have h : ∀ y ∈ xs, g y ≤ 0 := by
    intro y hy
    by_cases neg : f y < 0
    · exact hleft y hy neg
    · apply Classical.byContradiction
      intro pos
      exact no ⟨y, hy, by grind, by grind⟩
  have eq := (nonpos xs w g hw h).2 hg
  have neg : ∀ y ∈ xs, f y < 0 := by
    intro y hy
    have := eq y hy
    apply Classical.byContradiction
    intro nn
    exact no ⟨y, hy, by grind, by grind⟩
  have z := (nonpos xs w f hw (fun y hy => by have := neg y hy; grind)).2 hf
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
  have := neg x hx
  have := z x hx
  grind

private theorem neg_total (xs : List α) (w f : α → F) :
    total xs w (fun x => -f x) = -total xs w f := by
  unfold total
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; grind

/-- After subtracting the two means, take the least slope among points of
negative cost. The line of that slope through zero lies above those points.
Mix a point on the line with one found by the preceding lemma. -/
private theorem two_centered {xs : List α} {w f g : α → F}
    (hw : ∀ x ∈ xs, 0 < w x) (ne : xs ≠ [])
    (hf : total xs w f = 0) (hg : total xs w g = 0) :
    ∃ x ∈ xs, ∃ y ∈ xs, ∃ p : F, 0 ≤ p ∧ p ≤ 1 ∧
      p * f x + (1 - p) * f y = 0 ∧ 0 ≤ p * g x + (1 - p) * g y := by
  by_cases neg : ∃ x ∈ xs, f x < 0
  · obtain ⟨x, hx, fx, lo⟩ := least xs (fun i => f i < 0) (fun i => g i / f i) neg
    let s := g x / f x
    have sx : s * f x = g x := Field.div_mul_cancel (by grind)
    have ht : total xs w (fun z => g z - s * f z) = 0 := by
      rw [tilt, hf, hg]
      grind
    have hleft : ∀ z ∈ xs, f z < 0 → g z - s * f z ≤ 0 := by
      intro z hz fz
      have hs : s ≤ g z / f z := lo z hz fz
      have hz' : g z / f z * f z = g z := Field.div_mul_cancel (by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_right hs (show 0 ≤ -f z by grind)
      grind
    obtain ⟨y, hy, fy, gy⟩ := right_point hw hf ht ne hleft
    let p := f y / (f y - f x)
    have hp : p * (f y - f x) = f y := Field.div_mul_cancel (by grind)
    have d : 0 < f y - f x := by grind
    have p₀ : 0 ≤ p := by
      apply Classical.byContradiction
      intro h
      have := OrderedRing.mul_lt_mul_of_pos_right (show p < 0 by grind) d
      grind
    have p₁ : p ≤ 1 := by
      apply Classical.byContradiction
      intro h
      have := OrderedRing.mul_lt_mul_of_pos_right (show 1 < p by grind) d
      grind
    have mix : p * f x + (1 - p) * f y = 0 := by grind
    have eg := OrderedRing.mul_nonneg (show 0 ≤ 1-p by grind) gy
    have z : s * (p * f x + (1 - p) * f y) = 0 := by rw [mix]; grind
    refine ⟨x, hx, y, hy, p, p₀, p₁, mix, ?_⟩
    have eq : p * g x + (1-p) * g y = s * (p * f x + (1-p) * f y) +
                (1-p) * (g y - s * f y) := by rw [← sx]; grind
    rw [eq, z]
    grind
  · have h : ∀ x ∈ xs, -f x ≤ 0 := by
      intro x hx
      have hn : ¬ f x < 0 := fun hn => neg ⟨x, hx, hn⟩
      grind
    have ht : total xs w (fun x => -f x) = 0 := by
      rw [neg_total, hf]
      grind
    have eq := (nonpos xs w (fun x => -f x) hw h).2 ht
    obtain ⟨y, hy, _, gy⟩ := right_point hw hf hg ne
      (fun z hz fz => False.elim (neg ⟨z, hz, fz⟩))
    have := eq y hy
    exact ⟨y, hy, y, hy, 1, by grind, by grind, by grind, by grind⟩

/-- With normalized positive weights, two points of the original list
suffice to keep its mean cost and give at least its mean value. -/
theorem two_points (xs : List α) (w cost value : α → F)
    (hw : ∀ x ∈ xs, 0 < w x) (mass : (xs.map w).sum = 1) :
    ∃ x ∈ xs, ∃ y ∈ xs, ∃ p : F, 0 ≤ p ∧ p ≤ 1 ∧
      p * cost x + (1 - p) * cost y = total xs w cost ∧
      total xs w value ≤ p * value x + (1 - p) * value y := by
  have ne : xs ≠ [] := by
    intro h
    rw [h, List.map_nil, List.sum_nil] at mass
    grind
  have zero : ∀ f : α → F, total xs w (fun i => f i - total xs w f) = 0 := by
    intro f
    rw [centered, mass]
    grind
  obtain ⟨x, hx, y, hy, p, p₀, p₁, hc, hv⟩ :=
    two_centered hw ne (zero cost) (zero value)
  exact ⟨x, hx, y, hy, p, p₀, p₁, by grind, by grind⟩

private theorem scale_sum (xs : List α) (w : α → F) (a : F) :
    (xs.map fun i => a * w i).sum = a * (xs.map w).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem scale_total (xs : List α) (w f : α → F) (a : F) :
    total (xs.map fun i => (i, a * w i)) Prod.snd (fun z => f z.1) = a * total xs w f := by
  unfold total
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Proposition on two laws with exact constraints. For any finite list
of points (I/t,D/t) with their normalized weights, and any
0 < ε < 1, two laws suffice to use the full budget, retaining at least
(1 - ε) of the value. The two laws need not be different.

Here α can consist of all finite laws with positive moment. Entries
with zero weight or zero moment make no contribution and are omitted. -/
theorem two_laws (xs : List α) (w cost value : α → F)
    (available : ∀ s : F, 0 ≤ s → ∃ x : α, cost x = s ∧ value x = 0)
    {budget ε : F} (hε : 0 < ε) (hε' : ε < 1)
    (hw : ∀ x ∈ xs, 0 < w x) (mass : (xs.map w).sum ≤ 1)
    (hc : 0 ≤ total xs w cost) (hb : total xs w cost ≤ budget) :
    ∃ x y : α, ∃ p : F, 0 ≤ p ∧ p ≤ 1 ∧
      p * cost x + (1 - p) * cost y = budget ∧
      (1 - ε) * total xs w value ≤ p * value x + (1 - p) * value y := by
  let a := 1 - ε
  let r := 1 - a * (xs.map w).sum
  have ha : 0 < a := by unfold a; grind
  have hr : 0 < r := by
    have := OrderedRing.mul_le_mul_of_nonneg_left mass (show 0 ≤ a by grind)
    unfold r
    grind
  let s := (budget - a * total xs w cost) / r
  have hs : s * r = budget - a * total xs w cost := Field.div_mul_cancel (by grind)
  have hn : 0 ≤ s := by
    have := OrderedRing.mul_nonneg (show 0 ≤ ε by grind) hc
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_lt_mul_of_pos_right (show s < 0 by grind) hr
    grind
  obtain ⟨z, hz, hz'⟩ := available s hn
  let ys := (z, r) :: xs.map fun i => (i, a * w i)
  have pos : ∀ y ∈ ys, 0 < y.2 := by
    intro y hy
    rcases List.mem_cons.mp hy with he | hm
    · rw [he]
      exact hr
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
      rw [← e]
      exact OrderedRing.mul_pos ha (hw i hi)
  have norm : (ys.map Prod.snd).sum = 1 := by
    unfold ys
    rw [List.map_cons, List.sum_cons, List.map_map]
    change r + (xs.map fun i => a * w i).sum = 1
    rw [scale_sum]
    unfold r
    grind
  have eqn : ∀ f : α → F, total ys Prod.snd (fun y => f y.1) =
      r * f z + a * total xs w f := by
    intro f
    rw [← scale_total xs w f a]
    simp only [ys, total, List.map_cons, List.sum_cons]
  have cost_eq := eqn cost
  rw [hz] at cost_eq
  have val_eq := eqn value
  rw [hz'] at val_eq
  obtain ⟨x, _, y, _, p, p₀, p₁, eq, le⟩ :=
    two_points ys Prod.snd (fun z => cost z.1) (fun z => value z.1) pos norm
  rw [cost_eq] at eq
  rw [val_eq] at le
  exact ⟨x.1, y.1, p, p₀, p₁, by grind, by grind⟩

private theorem ratio_nonneg {p t : F} (hp : 0 ≤ p) (ht : 0 < t) : 0 ≤ p / t := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_lt_mul_of_pos_right (show p / t < 0 by grind) ht
  have : p / t * t = p := Field.div_mul_cancel (by grind)
  grind

/-- The conclusion in the original moment, total correlation and conditional
entropy coordinates. The law type is restricted to t > 0, as in the proof.
Scaling the weights back by t gives equality in both original constraints. -/
theorem two_laws_original (xs : List α) (w t I D : α → F)
    (ht : ∀ x, 0 < t x)
    (available : ∀ s : F, 0 ≤ s → ∃ x : α, I x = s * t x ∧ D x = 0)
    {budget ε : F} (hε : 0 < ε) (hε' : ε < 1)
    (hw : ∀ x ∈ xs, 0 < w x) (mass : total xs w t ≤ 1)
    (hI : 0 ≤ total xs w I) (hb : total xs w I ≤ budget) :
    ∃ (x y : α) (a b : F), 0 ≤ a ∧ 0 ≤ b ∧
      a * t x + b * t y = 1 ∧ a * I x + b * I y = budget ∧
      (1 - ε) * total xs w D ≤ a * D x + b * D y := by
  let v := fun x => w x * t x
  have pos : ∀ x ∈ xs, 0 < v x := fun x hx => OrderedRing.mul_pos (hw x hx) (ht x)
  have scale : ∀ f : α → F, total xs v (fun i => f i / t i) = total xs w f := by
    intro f
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    have h : f x / t x * t x = f x := Field.div_mul_cancel (by have := ht x; grind)
    unfold v
    rw [Semiring.mul_assoc, CommRing.mul_comm (t x), h]
  have ex : ∀ s : F, 0 ≤ s → ∃ x : α, I x / t x = s ∧ D x / t x = 0 := by
    intro s hs
    obtain ⟨x, hi, hd⟩ := available s hs
    refine ⟨x, ?_, ?_⟩
    · have h := Field.inv_mul_cancel (show t x ≠ 0 by have := ht x; grind)
      rw [hi, Field.div_eq_mul_inv, Semiring.mul_assoc, CommRing.mul_comm (t x), h]
      grind
    · rw [hd, Field.div_eq_mul_inv]
      grind
  obtain ⟨x, y, p, hp, hp', hi, hd⟩ :=
    two_laws xs v (fun i => I i / t i) (fun i => D i / t i) ex hε hε' pos mass
      (by rw [scale]; exact hI) (budget := budget) (by rw [scale]; exact hb)
  rw [scale] at hd
  refine ⟨x, y, p / t x, (1-p) / t y, ratio_nonneg hp (ht x),
          ratio_nonneg (by grind) (ht y), ?_, ?_, ?_⟩
  · rw [Field.div_mul_cancel (show t x ≠ 0 by have := ht x; grind),
        Field.div_mul_cancel (show t y ≠ 0 by have := ht y; grind)]
    grind
  · rw [Field.div_mul, Field.div_mul, ← Field.mul_div, ← Field.mul_div]
    exact hi
  · rw [Field.div_mul, Field.div_mul, ← Field.mul_div, ← Field.mul_div]
    exact hd

#print axioms two_points
#print axioms two_laws
#print axioms two_laws_original

end Heights

/-!
## Balance of the signed unit masses

In the lower bound for the energy gap, assign to each coordinate j the
pair (sqrt(p_j(k)), sqrt(p_j(-k))) for an integer k ≥ 1. The quadratic
sum over allowed partners is the square of the total sum of these entries
minus twice the sum of products within pairs. The identities below apply
to arbitrary pairs of field elements, with no positivity assumptions.
-/

namespace Heights
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

def mass (xs : List (F × F)) : F := (xs.map fun p => p.1 * p.1 + p.2 * p.2).sum
def entries (xs : List (F × F)) : F := (xs.map fun p => p.1 + p.2).sum
def partners (xs : List (F × F)) : F :=
  entries xs * entries xs - 2 * (xs.map fun p => p.1 * p.2).sum
def diffs (xs : List (F × F)) : F := (xs.map fun p => (p.1-p.2) * (p.1-p.2)).sum
def centeredSums (xs : List (F × F)) (u : F) : F :=
  (xs.map fun p => (p.1+p.2-u) * (p.1+p.2-u)).sum

private theorem expand_pairs (xs : List (F × F)) (m u : F) :
    (2*m-1) * mass xs + 2 * (xs.map fun p => p.1 * p.2).sum =
      (m-1) * diffs xs + m * centeredSums xs u +
      2*m*u*entries xs - m*(Nat.cast xs.length : F)*u*u := by
  unfold mass diffs centeredSums entries
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero]
    grind
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_add, Semiring.natCast_one]
    grind

/-- The mean u is the mean pair sum. In the paper all signed entries are
close to half this number when the deficit is small. -/
theorem signed_balance (xs : List (F × F)) (m u : F)
    (card : (Nat.cast xs.length : F) = m) (mean : entries xs = m*u) :
    (2*m-1) * mass xs - partners xs = (m-1) * diffs xs + m * centeredSums xs u := by
  have h := expand_pairs xs m u
  rw [card, mean] at h
  unfold partners
  rw [mean]
  grind

private theorem squares (xs : List (F × F)) (f : F × F → F) :
    0 ≤ (xs.map fun p => f p * f p).sum ∧
    ∀ p ∈ xs, f p * f p ≤ (xs.map fun q => f q * f q).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.not_mem_nil]; grind
  | cons p xs ih =>
    have h : 0 ≤ f p * f p := by
      by_cases hz : 0 ≤ f p
      · exact OrderedRing.mul_nonneg hz hz
      · have := OrderedRing.mul_nonneg (show 0 ≤ -f p by grind) (show 0 ≤ -f p by grind)
        grind
    rw [List.map_cons, List.sum_cons]
    constructor
    · grind
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · grind
      · have := ih.2 q hq
        grind

/-- Each of the two signed entries at an individual coordinate is
controlled by the deficit, uniformly in the other coordinates. -/
theorem entry_balance (xs : List (F × F)) (m u : F)
    (card : (Nat.cast xs.length : F) = m) (hm : 2 ≤ m)
    (mean : entries xs = m*u) (a b : F) (mem : (a,b) ∈ xs) :
    (2*a-u)*(2*a-u) + (2*b-u)*(2*b-u) ≤
      2 * ((2*m-1) * mass xs - partners xs) := by
  rw [signed_balance xs m u card mean]
  have d := squares xs (fun p => p.1 - p.2)
  have s := squares xs (fun p => p.1 + p.2 - u)
  have bound₁ : (a-b)*(a-b) ≤ diffs xs := d.2 _ mem
  have bound₂ : (a+b-u)*(a+b-u) ≤ centeredSums xs u := s.2 _ mem
  have := OrderedRing.mul_nonneg (show 0 ≤ m-2 by grind) (show 0 ≤ diffs xs from d.1)
  have := OrderedRing.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ centeredSums xs u from s.1)
  grind

#print axioms signed_balance
#print axioms entry_balance

end Heights
