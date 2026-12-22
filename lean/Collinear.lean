import Std

/-!
# Splitting a valuation

This file works over any linearly ordered field. The law space may be infinite.
In the paper take it to be the probability simplex on the records, with score
the weighted prefix entropy and price the expected cost at a full share.
The only analytic input for the first result is attainment of the extrema.
The proof uses lower envelopes of affine functions and does not need to assume
concavity, a choice of optimizer valid for all shares, or linearity.

The last part treats the optimized numerical comparison for constant monomial
coefficients. The analytic formula for the optimal local margins, the values
of the logarithms and the support asymptotics are outside this formalization.
-/

namespace Collinear
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable {Law : Type}

/-- The geometric maximum is H, and f(x) is H minus the optimal score
after subtracting x times the expected price. -/
structure Envelope (score price : Law → F) (H : F) (f : F → F) : Prop where
  maxScore : ∀ π, score π ≤ H
  bound : ∀ x π, f x ≤ H - score π + x * price π
  attained : ∀ x, ∃ π, f x = H - score π + x * price π

/-- A list records each share separately, including repeated equal shares. -/
def Admissible (δ : F) (xs : List F) : Prop :=
  xs.sum = 1 ∧ ∀ x ∈ xs, δ ≤ x

def Split (δ : F) (xs : List F) : Prop :=
  Admissible δ xs ∧ 2 ≤ xs.length

def ConstantOnSplits (δ : F) (f : F → F) : Prop :=
  ∃ s, ∀ xs, Split δ xs → (xs.map f).sum = s

private theorem sum_nonneg (xs : List F) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => rw [List.sum_nil]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons]
    grind

private theorem sum_ge_member (xs : List F) (h : ∀ x ∈ xs, 0 ≤ x) (x : F)
    (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have ht : ∀ z ∈ ys, 0 ≤ z := fun z hz => h z (by simp [hz])
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sum_nonneg ys ht
      grind
    · have := ih ht hx
      have := h y (by simp)
      grind

theorem split_share_bounds {δ : F} (hd : 0 < δ) {xs : List F} (hs : Split δ xs)
    (x : F) (hx : x ∈ xs) : 0 ≤ x ∧ x ≤ 1 - δ := by
  obtain ⟨⟨hsum, hlo⟩, hlen⟩ := hs
  have hn : ∀ z ∈ xs, 0 ≤ z := by
    intro z hz
    have := hlo z hz
    grind
  refine ⟨hn x hx, ?_⟩
  match xs with
  | [] => simp at hx
  | [y] => simp at hlen
  | y :: z :: zs =>
    have hy := hlo y (by simp)
    have hz := hlo z (by simp)
    have ht : ∀ w ∈ z :: zs, 0 ≤ w := fun w hw => hn w (by simp [hw])
    rw [List.sum_cons] at hsum
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sum_ge_member _ ht z (by simp)
      grind
    · have := sum_ge_member _ ht x hx
      grind

variable {score price : Law → F} {H δ : F} {f : F → F}

private theorem midpoint_equality (h3 : 3 * δ ≤ 1)
    (hc : ConstantOnSplits δ f) :
    ∃ m, m + m = 1 - δ ∧ f (1 - δ) = f m + f m := by
  let m := (1-δ)/2
  have h2 := Field.div_mul_cancel (x := 1-δ) (show (2:F) ≠ 0 by grind)
  have hm : m + m = 1 - δ := by unfold m; grind
  have hm' : δ ≤ m := by grind
  obtain ⟨s, hc⟩ := hc
  have hp : Split δ [δ,1-δ] := by
    simp only [Split, Admissible, List.sum_cons, List.sum_nil, List.mem_cons,
      List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  have hq : Split δ [δ,m,m] := by
    simp only [Split, Admissible, List.sum_cons, List.sum_nil, List.mem_cons,
      List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  have h₁ := hc _ hp
  have h₂ := hc _ hq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h₁ h₂
  exact ⟨m, hm, by grind⟩

/-- Lemma "A common maximizing law", forward direction.
The same law maximizes the geometric score and gives the exact lower
envelope for every x in the entire interval, including its endpoints. -/
theorem common_optimizer (E : Envelope score price H f)
    (h3 : 3 * δ ≤ 1) (hc : ConstantOnSplits δ f) :
    ∃ π, score π = H ∧ ∀ x, 0 ≤ x → x ≤ 1 - δ → f x = x * price π := by
  obtain ⟨m, hm, he⟩ := midpoint_equality h3 hc
  obtain ⟨π, hπ⟩ := E.attained m
  have hs := E.maxScore π
  have ha := E.bound (1-δ) π
  rw [← hm] at ha he
  have hsπ : score π = H := by grind
  have hfa : f (1-δ) = (1-δ) * price π := by rw [← hm]; grind
  refine ⟨π, hsπ, ?_⟩
  intro x hx hx'
  have hupper := E.bound x π
  obtain ⟨σ,hσ⟩ := E.attained x
  have hsσ := E.maxScore σ
  have hb := E.bound (1-δ) σ
  rw [hfa] at hb
  by_cases h : price π ≤ price σ
  · have := OrderedRing.mul_le_mul_of_nonneg_left h hx
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left hx'
      (show 0 ≤ price π - price σ by grind)
    grind

private theorem map_linear_sum (t : F) (xs : List F)
    (h : ∀ x ∈ xs, f x = x * t) : (xs.map f).sum = xs.sum * t := by
  induction xs with
  | nil => rw [List.map_nil, List.sum_nil]; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    grind

theorem split_total (hd : 0 < δ) {t : F}
    (hl : ∀ x, 0 ≤ x → x ≤ 1 - δ → f x = x * t)
    {xs : List F} (hs : Split δ xs) : (xs.map f).sum = t := by
  have h : ∀ x ∈ xs, f x = x * t := by
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := split_share_bounds hd hs x hx
    exact hl x hx₀ hx₁
  rw [map_linear_sum t xs h, hs.1.1]
  grind

/-- The equivalence in the same lemma, for all admissible finite partitions. -/
theorem split_iff_linear (E : Envelope score price H f)
    (hd : 0 < δ) (h3 : 3 * δ ≤ 1) :
    ConstantOnSplits δ f ↔ ∃ t, ∀ x, 0 ≤ x → x ≤ 1 - δ → f x = x * t := by
  constructor
  · intro h
    obtain ⟨π, _, hl⟩ := common_optimizer E h3 h
    exact ⟨price π,hl⟩
  · rintro ⟨t,hl⟩
    exact ⟨t,fun _ hs => split_total hd hl hs⟩

/-- The slope given by a common optimizer is the least expected price on the
geometric maximizing face. This identifies the linear term in the last section. -/
theorem least_price (E : Envelope score price H f) (h3 : 3 * δ ≤ 1)
    (hc : ConstantOnSplits δ f) :
    ∃ π, score π = H ∧
      (∀ x, 0 ≤ x → x ≤ 1 - δ → f x = x * price π) ∧
      ∀ σ, score σ = H → price π ≤ price σ := by
  obtain ⟨π, hπ, hl⟩ := common_optimizer E h3 hc
  refine ⟨π, hπ, hl, ?_⟩
  intro σ hσ
  have ha : 0 < 1 - δ := by grind
  have hb := E.bound (1-δ) σ
  rw [hl _ (by grind) (by grind)] at hb
  apply Classical.byContradiction
  intro h
  have hs : price σ < price π := by grind
  have := OrderedRing.mul_lt_mul_of_pos_left hs ha
  grind

/-- A full share has one unit less loss than any split. -/
def UnitGap (δ : F) (f : F → F) : Prop :=
  ∀ xs, Split δ xs → (xs.map f).sum = f 1 + 1

theorem gap_iff (E : Envelope score price H f) (hd : 0 < δ) (h3 : 3 * δ ≤ 1) :
    UnitGap δ f ↔
    ∃ t, (∀ x, 0 ≤ x → x ≤ 1 - δ → f x = x * t) ∧ f 1 = t - 1 := by
  constructor
  · intro h
    obtain ⟨π, _, hl⟩ := common_optimizer E h3 ⟨f 1 + 1, h⟩
    have hp : Split δ [δ,1-δ] := by
      simp only [Split, Admissible, List.sum_cons, List.sum_nil, List.mem_cons,
        List.not_mem_nil, List.length_cons, List.length_nil]
      grind
    have hsum := split_total hd hl hp
    rw [h _ hp] at hsum
    exact ⟨price π,hl,by grind⟩
  · rintro ⟨t,hl,hf⟩ xs hs
    rw [split_total hd hl hs, hf]
    grind

private theorem loss_one_index (hd : 0 < δ) {t : F}
    (hl : ∀ x, 0 ≤ x → x ≤ 1 - δ → f x = x * t)
    (h1 : f 1 = t - 1) {xs : List F} (hs : Admissible δ xs) :
    (xs.map f).sum + (if xs.length = 1 then 1 else 0) = t := by
  match xs with
  | [] =>
    have h := hs.1
    rw [List.sum_nil] at h
    grind
  | [x] =>
    have h := hs.1
    rw [List.sum_cons, List.sum_nil] at h
    have hx : x = 1 := by grind
    rw [hx]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil, h1]
    grind
  | x :: y :: ys =>
    have hsplit : Split δ (x::y::ys) := ⟨hs, by simp⟩
    rw [split_total hd hl hsplit]
    simp only [List.length_cons]
    grind

variable {Index : Type}

/-- The count identity for a list of indices. Each singleton contributes one
to the natural count. Each genuine split contributes zero. -/
theorem count_identity (indices : List Index) (δ t : Index → F)
    (loss : Index → F → F) (shares : Index → List F)
    (hd : ∀ p, 0 < δ p)
    (hl : ∀ p x, 0 ≤ x → x ≤ 1 - δ p → loss p x = x * t p)
    (h1 : ∀ p, loss p 1 = t p - 1)
    (hs : ∀ p, Admissible (δ p) (shares p)) :
    (indices.map fun p => ((shares p).map (loss p)).sum).sum +
      (Nat.cast (indices.countP fun p => (shares p).length == 1) : F)
    = (indices.map t).sum := by
  induction indices with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil, Semiring.natCast_zero]
    grind
  | cons p ps ih =>
    have h := loss_one_index (hd p) (hl p) (h1 p) (hs p)
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Semiring.natCast_add,
      beq_iff_eq]
    by_cases hx : (shares p).length = 1
    · rw [if_pos hx, Semiring.natCast_one]
      rw [if_pos hx] at h
      grind
    · rw [if_neg hx, Semiring.natCast_zero]
      rw [if_neg hx] at h
      grind

/-! ## Retaining a subset of the finite places

The first entry is a share. The Boolean indicates whether the corresponding
place is retained. In units of the chosen scale, moving a place to the
optimized side substitutes its first-order cost for its actual loss.
The following statement is uniform in the law space and the prices. -/

def charge (loss : F → F) (slope : F) (part : F × Bool) : F :=
  if part.2 then loss part.1 else part.1 * slope

def excess (loss : F → F) (slope : F) (part : F × Bool) : F :=
  if part.2 then part.1 * slope - loss part.1 else 0

private theorem sum_parts (E : Envelope score price H f) {k : F}
    (witness : ∃ π, score π = H ∧ price π = k)
    (xs : List (F × Bool)) (h : ∀ x ∈ xs, 0 ≤ x.1) :
    (xs.map (charge f k)).sum + (xs.map (excess f k)).sum =
        (xs.map Prod.fst).sum * k ∧
    0 ≤ (xs.map (excess f k)).sum := by
  obtain ⟨π,hπ,hk⟩ := witness
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons part xs ih =>
    obtain ⟨hs,hn⟩ := ih (fun x hx => h x (by simp [hx]))
    have hb := E.bound part.1 π
    rw [hπ, hk] at hb
    simp only [List.map_cons, List.sum_cons, charge, excess]
    cases hp : part.2 <;> grind

private theorem total_charges (indices : List Index) (price : Index → Law → F)
    (loss : Index → F → F) (slope : Index → F)
    (parts : Index → List (F × Bool))
    (E : ∀ p, Envelope score (price p) H (loss p))
    (witness : ∀ p, ∃ π, score π = H ∧ price p π = slope p)
    (h : ∀ p, (parts p |>.map Prod.fst).sum = 1 ∧ ∀ x ∈ parts p, 0 ≤ x.1) :
    (indices.map fun p => ((parts p).map (charge (loss p) (slope p))).sum).sum +
      (indices.map fun p => ((parts p).map (excess (loss p) (slope p))).sum).sum =
      (indices.map slope).sum ∧
    0 ≤ (indices.map fun p => ((parts p).map (excess (loss p) (slope p))).sum).sum := by
  induction indices with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons p ps ih =>
    obtain ⟨hs,hn⟩ := sum_parts (E p) (witness p) (parts p) (h p).2
    rw [(h p).1] at hs
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem face_sum (indices : List Index) (price : Index → Law → F)
    (slope : Index → F) (π : Law) (h : ∀ p, slope p ≤ price p π) :
    (indices.map slope).sum ≤ (indices.map fun p => price p π).sum := by
  induction indices with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons p ps ih =>
    have := h p
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Corollary on retained places, algebraic part. For every maximizing law π
the difference is exactly the sum of the complete-record term, the excess
of the expected prices over their face minima, and the retained deficits.
The lower bound holds before maximizing over π. -/
theorem retained_margin (indices : List Index) (price : Index → Law → F)
    (loss : Index → F → F) (slope : Index → F)
    (parts : Index → List (F × Bool))
    (E : ∀ p, Envelope score (price p) H (loss p))
    (witness : ∀ p, ∃ π, score π = H ∧ price p π = slope p)
    (minimal : ∀ p π, score π = H → slope p ≤ price p π)
    (h : ∀ p, (parts p |>.map Prod.fst).sum = 1 ∧ ∀ x ∈ parts p, 0 ≤ x.1)
    (π : Law) (hπ : score π = H) (recordTerm : F) :
    let charges := (indices.map fun p =>
      ((parts p).map (charge (loss p) (slope p))).sum).sum
    let deficits := (indices.map fun p =>
      ((parts p).map (excess (loss p) (slope p))).sum).sum
    let full := (indices.map fun p => price p π).sum
    recordTerm + full - charges =
      recordTerm + (full - (indices.map slope).sum) + deficits ∧
    recordTerm + deficits ≤ recordTerm + full - charges ∧
    0 ≤ deficits := by
  dsimp only
  have ht := total_charges indices price loss slope parts E witness h
  have hf := face_sum indices price slope π (fun p => minimal p π hπ)
  grind

/-- This assignment is independent of the loss functions, prices and scale. -/
def assigned (single : Bool) (keep : Bool → Bool) : List (F × Bool) :=
  if single then [(1,keep false)]
  else [(1/2,keep false), (1/2,keep true)]

theorem assigned_shares (single : Bool) (keep : Bool → Bool)
    (h2 : δ + δ ≤ 1) :
    Admissible δ ((assigned single keep).map Prod.fst) ∧
    (((assigned single keep : List (F × Bool)).length == 1) = single) := by
  have hm := Field.div_mul_cancel (x := (1:F)) (show (2:F) ≠ 0 by grind)
  cases single <;> simp [assigned, Admissible] <;> grind

/-- Every choice of the indices carrying one share passes the optimized
numerical comparisons. Only the normalized nonnegative record term and
the expected price at a maximizing law appear on the right. -/
theorem every_assignment (indices : List Index) (single : Index → Bool)
    (keep : Index → Bool → Bool) (price : Index → Law → F)
    (loss : Index → F → F) (slope : Index → F)
    (E : ∀ p, Envelope score (price p) H (loss p))
    (witness : ∀ p, ∃ π, score π = H ∧ price p π = slope p)
    (minimal : ∀ p π, score π = H → slope p ≤ price p π)
    (π : Law) (hπ : score π = H) (recordTerm : F) (hn : 0 ≤ recordTerm) :
    (indices.map fun p => ((assigned (single p) (keep p)).map
      (charge (loss p) (slope p))).sum).sum ≤
      recordTerm + (indices.map fun p => price p π).sum := by
  let parts := fun p => (assigned (single p) (keep p) : List (F × Bool))
  have h : ∀ p, (parts p |>.map Prod.fst).sum = 1 ∧ ∀ x ∈ parts p, 0 ≤ x.1 := by
    intro p
    have hm := Field.div_mul_cancel (x := (1:F)) (show (2:F) ≠ 0 by grind)
    unfold parts
    cases single p <;> simp [assigned] <;> grind
  have hmargin :=
    retained_margin indices price loss slope parts E witness minimal h π hπ recordTerm
  dsimp only [parts] at hmargin
  grind

#print axioms split_share_bounds
#print axioms common_optimizer
#print axioms split_total
#print axioms split_iff_linear
#print axioms least_price
#print axioms gap_iff
#print axioms count_identity
#print axioms retained_margin
#print axioms assigned_shares
#print axioms every_assignment

end Collinear
