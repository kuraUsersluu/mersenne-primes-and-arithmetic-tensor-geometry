import Std

/-!
# Fixed tensor restrictions in a Fourier basis

In the paper, *Fixed restrictions over the complex numbers*, a tuple in S_{d,u}
has a basis vector in each input space. Here it has index (u,a) with
a : Fin (slots u). The three maps are represented by their columns, indexed
by the same pairs and independent of the target c. The scalar weight of a
tuple is allowed to be any nonzero field element.

The theorem assumes the two orthogonality relations for the analysis and
synthesis matrices. It proves the exact rank criterion over any such field.
For a diagonal supported at one target the proof of the necessary rank
bound uses elimination on a matrix slice. We then prove the tuple counts
and the minimum formulas in *Diagonal sizes at arbitrary powers*. For the
rational part we work with the orbit sum itself, assuming the two stated
properties of the finite partition. Descent and the trace-form subrank
formula are outside this file.
-/

namespace TensorFrequency
open Lean.Grind

variable {F : Type} [Field F]

/-- Sum over all indices of a finite basis. -/
def total : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun j => f j.succ)

private theorem total_zero (n : Nat) : total n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, AddCommMonoid.add_zero]

private theorem total_add (n : Nat) (x y : Fin n → F) :
    total n (fun a => x a + y a) = total n x + total n y := by
  induction n with
  | zero => simp only [total, AddCommMonoid.add_zero]
  | succ n ih =>
    simp only [total]
    rw [ih (fun a => x a.succ) (fun a => y a.succ)]
    grind

private theorem mul_total (b : F) (n : Nat) (x : Fin n → F) :
    b * total n x = total n (fun i => b * x i) := by
  induction n with
  | zero => simp only [total, Semiring.mul_zero]
  | succ n ih =>
    simp only [total]
    rw [← ih (fun a => x a.succ)]
    grind

private theorem exchange (m n : Nat) (f : Fin m → Fin n → F) :
    total m (fun i => total n (f i)) =
      total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => simp only [total, total_zero]
  | succ m ih =>
    simp only [total]
    rw [ih (fun i j => f i.succ j), total_add]

private theorem select (n : Nat) (i : Fin n) (f : Fin n → F) :
    total n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [total, if_true, Ne.symm (Fin.succ_ne_zero _), if_false,
        total_zero, AddCommMonoid.add_zero]
    | succ i =>
      simp only [total, Fin.succ_ne_zero, if_false, Fin.succ_inj, AddCommMonoid.zero_add]
      exact ih i (fun j => f j.succ)

/-- Analysis uses the normalized character matrix. Synthesis uses its inverse. -/
structure Transform (F : Type) [Field F] (n : Nat) where
  analysis : Fin n → Fin n → F
  synthesis : Fin n → Fin n → F
  at_frequency : ∀ u v,
    total n (fun c => analysis u c * synthesis c v) = if u = v then 1 else 0
  at_target : ∀ c d,
    total n (fun u => synthesis c u * analysis u d) = if c = d then 1 else 0

variable {n : Nat} {X Y Z : Type}

private theorem invert (A B : Fin n → Fin n → F)
    (h : ∀ i j, total n (fun k => A i k * B k j) = if i = j then 1 else 0)
    (x : Fin n → F) (i : Fin n) :
    total n (fun k => A i k * total n (fun j => B k j * x j)) = x i := by
  simp only [mul_total]
  rw [exchange n n (fun k j => A i k * (B k j * x j))]
  have aux (j : Fin n) :
      total n (fun k => A i k * (B k j * x j)) = if i = j then x j else 0 := by
    have hx : (fun k => A i k * (B k j * x j)) =
        (fun k => x j * (A i k * B k j)) := by
      funext k
      grind
    rw [hx, ← mul_total, h]
    split <;> grind
  simp only [aux]
  exact select n i x

abbrev Tensor (F X Y Z : Type) := X → Y → Z → F

def coefficient (T : Transform F n) (W : Fin n → Tensor F X Y Z) (u : Fin n) :
    Tensor F X Y Z :=
  fun i j k => total n (fun c => T.analysis u c * W c i j k)

/-- A sum of r simple tensors, allowing zero summands. -/
def RankLE (r : Nat) (W : Tensor F X Y Z) : Prop :=
  ∃ (P : Fin r → X → F) (Q : Fin r → Y → F) (R : Fin r → Z → F),
    ∀ i j k, W i j k = total r (fun a => P a i * Q a j * R a k)

/-- Apply three fixed matrices to a diagonal input whose (u,a) diagonal
entry at c equals synthesis c u times weight u a. -/
def Restricts (T : Transform F n) (slots : Fin n → Nat)
    (weight : (u : Fin n) → Fin (slots u) → F) (W : Fin n → Tensor F X Y Z) : Prop :=
  ∃ (P : (u : Fin n) → Fin (slots u) → X → F)
    (Q : (u : Fin n) → Fin (slots u) → Y → F)
    (R : (u : Fin n) → Fin (slots u) → Z → F),
    ∀ c i j k, W c i j k = total n (fun u => T.synthesis c u *
      total (slots u) (fun a => weight u a * P u a i * Q u a j * R u a k))

/-- Exact Fourier criterion, with an independent rank bound at each frequency. -/
theorem fixed_restriction_iff (T : Transform F n) (slots : Fin n → Nat)
    (weight : (u : Fin n) → Fin (slots u) → F) (hw : ∀ u a, weight u a ≠ 0)
    (W : Fin n → Tensor F X Y Z) :
    Restricts T slots weight W ↔ ∀ u, RankLE (slots u) (coefficient T W u) := by
  constructor
  · rintro ⟨P,Q,R,h⟩ u
    refine ⟨fun a i => weight u a * P u a i, Q u, R u, ?_⟩
    intro i j k
    simp only [coefficient,h]
    exact invert T.analysis T.synthesis T.at_frequency
      (fun v => total (slots v) (fun a => weight v a * P v a i * Q v a j * R v a k)) u
  · intro h
    unfold RankLE at h
    obtain ⟨P,h⟩ := Classical.axiomOfChoice h
    obtain ⟨Q,h⟩ := Classical.axiomOfChoice h
    obtain ⟨R,h⟩ := Classical.axiomOfChoice h
    refine ⟨fun u a i => P u a i / weight u a, Q, R, ?_⟩
    intro c i j k
    have cancel (u : Fin n) (a : Fin (slots u)) :
        weight u a * (P u a i / weight u a) = P u a i := by
      have := Field.div_mul_cancel (x := P u a i) (hw u a)
      grind
    simp only [cancel, ← h]
    exact (invert T.synthesis T.analysis T.at_target (fun d => W d i j k) c).symm

/-- Skip the pivot index in elimination. -/
private def omitIndex {t : Nat} (p : Fin (t+1)) (i : Fin t) : Fin (t+1) :=
  ⟨if i.val < p.val then i.val else i.val+1, by split <;> omega⟩

private theorem omit_ne {t : Nat} (p : Fin (t+1)) (i : Fin t) :
    omitIndex p i ≠ p := by
  intro h
  have hh := congrArg Fin.val h
  simp only [omitIndex] at hh
  split at hh <;> omega

private theorem omit_inj {t : Nat} (p : Fin (t+1)) (i j : Fin t) :
    omitIndex p i = omitIndex p j ↔ i = j := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    simp only [omitIndex] at hh
    apply Fin.ext
    split at hh <;> split at hh <;> omega
  · rintro rfl
    rfl

/-- If a nonzero scalar matrix of size t is a sum of r outer products then t ≤ r. -/
private theorem matrix_bound {r t : Nat} (b : F) (hb : b ≠ 0)
    (P Q : Fin r → Fin t → F)
    (h : ∀ i j, total r (fun a => P a i * Q a j) = if i = j then b else 0) :
    t ≤ r := by
  induction r generalizing t with
  | zero =>
    cases t with
    | zero => exact Nat.le_refl _
    | succ t =>
      have e := h 0 0
      simp only [total, if_true] at e
      exact False.elim (hb e.symm)
  | succ r ih =>
    cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      by_cases hp : ∃ p, P 0 p ≠ 0
      · obtain ⟨p,hp⟩ := hp
        let k := omitIndex p
        let x := fun i => P 0 (k i) / P 0 p
        let A := fun (a : Fin r) i => P a.succ (k i) + (-x i) * P a.succ p
        let B := fun (a : Fin r) j => Q a.succ (k j)
        apply Nat.succ_le_succ
        apply ih A B
        intro i j
        have hi := h (k i) (k j)
        have hj := h p (k j)
        rw [if_neg (Ne.symm (omit_ne p j))] at hj
        simp only [k, omit_inj] at hi
        have pivot : x i * P 0 p = P 0 (k i) := Field.div_mul_cancel hp
        have hfun :
            (fun a => A a i * B a j) =
            (fun a : Fin r => P a.succ (k i) * Q a.succ (k j) +
              (-x i) * (P a.succ p * Q a.succ (k j))) := by
          funext a
          dsimp only [A,B]
          grind
        rw [hfun, total_add, ← mul_total]
        rw [total] at hi hj
        grind
      · have hz (i : Fin (t+1)) : P 0 i = 0 := Classical.byContradiction
          (fun hne => hp ⟨i,hne⟩)
        have he := ih (fun a => P a.succ) (fun a => Q a.succ) (by
          intro i j
          have h' := h i j
          rw [total, hz, Semiring.zero_mul, AddCommMonoid.zero_add] at h'
          exact h')
        omega

def diagonal (b : F) (t : Nat) : Tensor F (Fin t) (Fin t) (Fin t) :=
  fun i j k => if i = j ∧ j = k then b else 0

/-- The slot count for a nonzero weighted diagonal is exact. -/
theorem diagonal_rank_iff (b : F) (hb : b ≠ 0) (r t : Nat) :
    RankLE r (diagonal b t) ↔ t ≤ r := by
  constructor
  · rintro ⟨P,Q,R,h⟩
    apply matrix_bound b hb P (fun a j => Q a j * R a j)
    intro i j
    have hh := h i j j
    simp only [diagonal, and_true] at hh
    rw [hh]
    apply congrArg (total r)
    funext a
    grind
  · intro ht
    let k := Fin.castLE ht
    refine ⟨fun a i => if k i = a then b else 0, fun a j => if k j = a then 1 else 0,
      fun a l => if k l = a then 1 else 0, ?_⟩
    intro i j l
    let f := fun a => b * (if k j = a then 1 else 0) * (if k l = a then 1 else 0)
    have e :
        (fun a => (if k i = a then b else 0) *
            (if k j = a then 1 else 0) * (if k l = a then 1 else 0)) =
        (fun a => if k i = a then f a else 0) := by
      funext a
      dsimp only [f]
      split <;> simp [Semiring.zero_mul]
    rw [e, select]
    have inj (a d : Fin t) : k a = k d ↔ a = d := by
      constructor
      · intro h
        exact Fin.ext (congrArg (@Fin.val r) h)
      · rintro rfl
        rfl
    simp only [diagonal,f,inj]
    split <;> split <;> split <;> grind

/-- At any target c₀ whose analysis column has no zero, the largest
obtainable diagonal supported at c₀ is the minimum of all slot counts. -/
theorem indicator_diagonal_iff (T : Transform F n) (slots : Fin n → Nat)
    (weight : (u : Fin n) → Fin (slots u) → F) (hw : ∀ u a, weight u a ≠ 0)
    (c₀ : Fin n) (hc : ∀ u, T.analysis u c₀ ≠ 0) (t : Nat) :
    Restricts T slots weight (fun c => diagonal (if c₀ = c then 1 else 0) t) ↔
    ∀ u, t ≤ slots u := by
  rw [fixed_restriction_iff T slots weight hw]
  have coeff (u : Fin n) : coefficient T
      (fun c => diagonal (if c₀ = c then 1 else 0) t) u = diagonal (T.analysis u c₀) t := by
    funext i j k
    unfold coefficient diagonal
    by_cases h : i = j ∧ j = k
    · simp only [if_pos h]
      have eq : (fun c => T.analysis u c * (if c₀ = c then 1 else 0)) =
          (fun c => if c₀ = c then T.analysis u c else 0) := by
        funext c
        split <;> grind
      rw [eq]
      exact select n c₀ (T.analysis u)
    · simp only [if_neg h, Semiring.mul_zero, total_zero]
  simp only [coeff, diagonal_rank_iff _ (hc _)]

#print axioms fixed_restriction_iff
#print axioms diagonal_rank_iff
#print axioms indicator_diagonal_iff

/-! ## Ordered tuples of nonzero letters in one finite abelian group

The list below contains each nonzero group element exactly once. In the
application G is the character group and its size is letters.length + 1.
-/

variable {G : Type} [AddCommGroup G]

structure Alphabet (G : Type) [AddCommGroup G] where
  letters : List G
  unique : letters.Nodup
  mem : ∀ x, x ∈ letters ↔ x ≠ 0

namespace Alphabet

def words (A : Alphabet G) : Nat → List (List G)
  | 0 => [[]]
  | d+1 => (A.words d).flatMap (fun w => A.letters.map (fun x => x :: w))

theorem mem_words (A : Alphabet G) (d : Nat) (w : List G) :
    w ∈ A.words d ↔ w.length = d ∧ ∀ x ∈ w, x ≠ 0 := by
  induction d generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ d ih =>
    rw [words, List.mem_flatMap]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨hlen,hne⟩ := (ih v).mp hv
      exact ⟨by simp [hlen], by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (A.mem _).mp hx
        · exact hne _ hy⟩
    · rintro ⟨hlen,hne⟩
      cases w with
      | nil => simp at hlen
      | cons x v =>
        refine ⟨v,(ih v).mpr ⟨by simpa using hlen, ?_⟩, ?_⟩
        · intro y hy
          exact hne y (List.mem_cons.mpr (.inr hy))
        · exact List.mem_map.mpr ⟨x,(A.mem x).mpr (hne x (by simp)),rfl⟩

theorem nodup_words (A : Alphabet G) (d : Nat) : (A.words d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro w _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h he => h (List.cons.inj he).1) A.unique
    · apply List.Pairwise.imp _ ih
      intro w v hw x hx y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact fun h => hw (List.cons.inj h).2

theorem length_words (A : Alphabet G) (d : Nat) :
    (A.words d).length = A.letters.length ^ d := by
  have h (ws : List (List G)) :
      (ws.flatMap (fun w => A.letters.map (fun x => x :: w))).length =
        ws.length * A.letters.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  induction d with
  | zero => simp [words]
  | succ d ih => rw [words, h, ih, Nat.pow_succ]

variable [DecidableEq G]

def count (A : Alphabet G) (d : Nat) (u : G) : Nat :=
  (A.words d).countP (fun w => w.sum == u)

omit [AddCommGroup G] in
private theorem count_once (l : List G) (h : l.Nodup) (x : G) (hx : x ∈ l) :
    l.count x = 1 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp h
    by_cases he : y = x
    · subst y
      rw [List.count_cons_self, List.count_eq_zero.mpr hy]
    · rw [List.count_cons_of_ne he]
      exact ih ht ((List.mem_cons.mp hx).resolve_left (Ne.symm he))

/-- A word can be extended to have sum u in exactly one way unless it
already sums to u, in which case the required letter would be zero. -/
private theorem extension_count (A : Alphabet G) (u : G) (w : List G) :
    (A.letters.map (fun x => x :: w)).countP (fun v => v.sum == u) +
      (if (w.sum == u) = true then 1 else 0) = 1 := by
  have e : (A.letters.map (fun x => x :: w)).countP (fun v => v.sum == u) =
      A.letters.count (u - w.sum) := by
    rw [List.countP_map, List.count_eq_countP]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, List.sum_cons, beq_iff_eq]
    exact ⟨fun h => (AddCommGroup.sub_eq_iff.mpr h.symm).symm,
      fun h => (AddCommGroup.sub_eq_iff.mp h.symm).symm⟩
  simp only [e, beq_iff_eq]
  by_cases eq : w.sum = u
  · have hn : u - w.sum ∉ A.letters := by
      rw [A.mem, AddCommGroup.sub_eq_zero_iff.mpr eq.symm]
      simp
    rw [List.count_eq_zero.mpr hn, if_pos eq]
  · have hm := (A.mem (u - w.sum)).mpr
      (fun h => eq (AddCommGroup.sub_eq_zero_iff.mp h).symm)
    rw [count_once _ A.unique _ hm, if_neg eq]

theorem recurrence (A : Alphabet G) (d : Nat) (u : G) :
    A.count (d+1) u + A.count d u = A.letters.length ^ d := by
  rw [← A.length_words d, count, count, words]
  generalize A.words d = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons]
    have h := A.extension_count u w
    omega

/-- Both tuple counts of the paper, multiplied by the group order. -/
theorem count_formula (A : Alphabet G) (d : Nat) (u : G) :
    ((A.letters.length : Int) + 1) * (A.count d u : Int) =
      (A.letters.length : Int) ^ d +
        (-1 : Int) ^ d * (if u = 0 then (A.letters.length : Int) else -1) := by
  induction d with
  | zero =>
    simp only [count,words,List.countP_singleton,List.sum_nil,beq_iff_eq,Int.pow_zero]
    by_cases h : u = 0 <;> simp [h,Ne.symm,Int.add_comm]
  | succ d ih =>
    have h := congrArg (fun x : Nat => (x : Int)) (A.recurrence d u)
    simp only [Int.natCast_add,Int.natCast_pow] at h
    rw [Int.pow_succ, Int.pow_succ]
    grind

theorem count_gap (A : Alphabet G) (d : Nat) (u : G) (hu : u ≠ 0) :
    (A.count d 0 : Int) - (A.count d u : Int) = (-1 : Int) ^ d := by
  have h₀ := A.count_formula d 0
  have h₁ := A.count_formula d u
  rw [if_pos rfl] at h₀
  rw [if_neg hu] at h₁
  apply Int.eq_of_mul_eq_mul_left (show (A.letters.length : Int) + 1 ≠ 0 by omega)
  grind

private theorem sign (d : Nat) :
    (-1 : Int) ^ d = if d % 2 = 0 then 1 else -1 := by
  have h : (-1 : Int) ^ (2*(d/2)) = 1 := by
    rw [Int.pow_mul, show (-1 : Int) ^ 2 = 1 by decide, Int.one_pow]
  have h' := Int.pow_add (-1) (2*(d/2)) (d%2)
  rw [show 2*(d/2) + d%2 = d by omega,h,Int.one_mul] at h'
  rw [h']
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]

/-- The minimum over all tuple counts, including d = 0. -/
theorem minimum (A : Alphabet G) (d t : Nat) (v : G) (hv : v ≠ 0) :
    (∀ u, t ≤ A.count d u) ↔ t ≤ if d % 2 = 0 then A.count d v else A.count d 0 := by
  constructor
  · intro h
    split
    · exact h v
    · exact h 0
  · intro h u
    have h₁ := A.count_gap d v hv
    rw [sign] at h₁
    by_cases hu : u = 0
    · subst u
      split at h <;> split at h₁ <;> omega
    · have h₂ := A.count_gap d u hu
      rw [sign] at h₂
      by_cases hd : d % 2 = 0
      · rw [if_pos hd] at h h₁ h₂
        omega
      · rw [if_neg hd] at h h₁ h₂
        omega

end Alphabet

/-- The one-group diagonal size at every tensor power in character bases.
The transform is arbitrary subject to orthogonality. The frequency list
covers the group, and every entry of the chosen analysis column is nonzero. -/
theorem single_group_iff [DecidableEq G] (T : Transform F n) (A : Alphabet G)
    (χ : Fin n → G) (onto : ∀ u, ∃ i, χ i = u) (d : Nat)
    (weight : (i : Fin n) → Fin (A.count d (χ i)) → F) (hw : ∀ i a, weight i a ≠ 0)
    (c₀ : Fin n) (hc : ∀ i, T.analysis i c₀ ≠ 0) (v : G) (hv : v ≠ 0) (t : Nat) :
    Restricts T (fun i => A.count d (χ i)) weight
      (fun c => diagonal (if c₀ = c then 1 else 0) t) ↔
    t ≤ if d % 2 = 0 then A.count d v else A.count d 0 := by
  rw [indicator_diagonal_iff T _ weight hw c₀ hc t, ← A.minimum d t v hv]
  constructor
  · intro h u
    obtain ⟨i,rfl⟩ := onto u
    exact h i
  · exact fun h i => h (χ i)

#print axioms Alphabet.mem_words
#print axioms Alphabet.nodup_words
#print axioms Alphabet.length_words
#print axioms Alphabet.recurrence
#print axioms Alphabet.count_formula
#print axioms Alphabet.count_gap
#print axioms Alphabet.minimum
#print axioms single_group_iff

/-! ## The minimum of the rational orbit sums

The input to this part is a partition of each frequency fibre. We require
only two properties of the character action. At a self-inverse frequency,
inversion permutes each orbit. Also, a tuple with all but its first letter
killed by two is a singleton orbit: the first letter is determined by the
fixed sum and the other letters. No trace-rank formula is assumed here.
-/

namespace Alphabet

variable [DecidableEq G]

def two (x : G) := decide (x + x = 0)

def twoWord (w : List G) := w.all two

def fibre (A : Alphabet G) (d : Nat) (u : G) :=
  (A.words d).filter (fun w => w.sum == u)

/-- Number of tuples in the fibre whose tail consists of elements killed by two. -/
def tailCount (A : Alphabet G) (d : Nat) (u : G) : Nat :=
  (A.fibre d u).countP (fun w => twoWord w.tail)

omit [DecidableEq G] in
private theorem double_add (x y : G) : x + y + (x + y) = x + x + (y + y) := by
  rw [AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc y x y,
    AddCommMonoid.add_comm y x, AddCommMonoid.add_assoc x y y, ← AddCommMonoid.add_assoc]

private theorem two_sum (w : List G) (h : twoWord w = true) : w.sum + w.sum = 0 := by
  induction w with
  | nil => simp only [List.sum_nil,AddCommMonoid.add_zero]
  | cons x w ih =>
    simp only [twoWord,List.all_cons,two,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := ih h.2
    rw [List.sum_cons]
    rw [double_add, h.1, e, AddCommMonoid.add_zero]

private theorem tail_iff (w : List G) (h : w.sum + w.sum = 0) :
    twoWord w.tail = true ↔ twoWord w = true := by
  cases w with
  | nil => rfl
  | cons x w =>
    rw [List.tail_cons]
    constructor
    · intro ht
      have hw := two_sum w ht
      rw [List.sum_cons] at h
      have hx : x + x = 0 := by
        rw [double_add,hw,AddCommMonoid.add_zero] at h
        exact h
      have e : two x = true := by simp [two,hx]
      change (two x && twoWord w) = true
      simp [e,ht]
    · simp only [twoWord,List.all_cons,Bool.and_eq_true]
      exact fun h => h.2

private theorem all_two_count (A : Alphabet G) (d : Nat) :
    (A.words d).countP twoWord = (A.letters.countP two) ^ d := by
  have aux (ws : List (List G)) :
      (ws.flatMap (fun w => A.letters.map (fun x => x :: w))).countP twoWord =
        ws.countP twoWord * A.letters.countP two := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_map]
      by_cases ht : twoWord w = true
      · have he : (twoWord ∘ fun x => x :: w) = (two : G → Bool) := by
          funext x
          change (two x && twoWord w) = _
          simp [ht]
        rw [he, if_pos ht, Nat.succ_mul, Nat.add_comm]
      · have he : A.letters.countP (twoWord ∘ fun x => x :: w) = 0 := by
          apply List.countP_eq_zero.mpr
          intro x _
          change ¬(two x && twoWord w) = true
          simp [ht]
        rw [he, if_neg ht, Nat.add_zero, Nat.zero_add]
  induction d with
  | zero => simp [words,twoWord]
  | succ d ih => rw [words,aux,ih,Nat.pow_succ]

private theorem tail_step (A : Alphabet G) (d : Nat) (u : G) :
    A.tailCount (d+1) u + (A.fibre d u).countP twoWord =
       (A.letters.countP two) ^ d := by
  rw [← all_two_count A d, tailCount, fibre, fibre, words,
    List.countP_filter, List.countP_filter]
  generalize A.words d = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons,List.countP_append,List.countP_cons,List.countP_cons]
    by_cases ht : twoWord w = true
    · have h := A.extension_count u w
      rw [List.countP_map] at h
      rw [List.countP_map]
      simp only [Function.comp_def,List.tail_cons,ht,Bool.true_and,if_true] at h ih ⊢
      omega
    · have hf : twoWord w = false := by cases h : twoWord w <;> simp_all
      rw [List.countP_map]
      simp only [Function.comp_def,List.tail_cons,hf,Bool.false_and,Bool.false_eq_true,
        if_false]
      have hz : A.letters.countP (fun _ => false) = 0 := by simp
      omega

theorem tail_recurrence (A : Alphabet G) (d : Nat) (u : G) (hu : u + u = 0) :
    A.tailCount (d+1) u + A.tailCount d u = (A.letters.countP two) ^ d := by
  have e : A.tailCount d u = (A.fibre d u).countP twoWord := by
    apply List.countP_congr
    intro w hw
    have h := beq_iff_eq.mp (List.mem_filter.mp hw).2
    exact tail_iff w (by rw [h,hu])
  rw [e]
  exact A.tail_step d u

theorem tail_outside (A : Alphabet G) (d : Nat) (u : G) (hu : u + u ≠ 0) :
    A.tailCount (d+1) u = (A.letters.countP two) ^ d := by
  have e : (A.fibre d u).countP twoWord = 0 := by
    apply List.countP_eq_zero.mpr
    intro w hw ht
    have h := beq_iff_eq.mp (List.mem_filter.mp hw).2
    exact hu (by rw [← h]; exact two_sum w ht)
  have hh := A.tail_step d u
  rw [e, Nat.add_zero] at hh
  exact hh

/-- At a self-inverse frequency this is the formula for the tuple count
in the subgroup killed by two. -/
theorem tail_formula (A : Alphabet G) (d : Nat) (u : G) (hu : u + u = 0) :
    ((A.letters.countP two : Int) + 1) * (A.tailCount d u : Int) =
      (A.letters.countP two : Int) ^ d +
        (-1 : Int) ^ d * (if u = 0 then (A.letters.countP two : Int) else -1) := by
  induction d with
  | zero =>
    simp only [tailCount,fibre,List.countP_filter,words,List.countP_singleton,
      List.sum_nil,List.tail_nil,twoWord,List.all_nil,Bool.true_and,beq_iff_eq,Int.pow_zero]
    by_cases h : u = 0 <;> simp [h,Ne.symm,Int.add_comm]
  | succ d ih =>
    have h := congrArg (fun x : Nat => (x : Int)) (A.tail_recurrence d u hu)
    simp only [Int.natCast_add,Int.natCast_pow] at h
    rw [Int.pow_succ, Int.pow_succ]
    grind

private theorem tail_gap (A : Alphabet G) (d : Nat) (u : G) (hu : u ≠ 0)
    (ht : u + u = 0) :
    (A.tailCount d 0 : Int) - (A.tailCount d u : Int) = (-1 : Int) ^ d := by
  have h₀ := A.tail_formula d 0 (AddCommMonoid.add_zero _)
  have h₁ := A.tail_formula d u ht
  rw [if_pos rfl] at h₀
  rw [if_neg hu] at h₁
  apply Int.eq_of_mul_eq_mul_left (show (A.letters.countP two : Int) + 1 ≠ 0 by omega)
  grind

end Alphabet
namespace Alphabet
variable [DecidableEq G]

/-- A partition of the tuple fibre with the two properties used below.
The orbits in the rational restriction criterion have these properties. -/
structure Fibres (A : Alphabet G) (d : Nat) where
  parts : G → List (List (List G))
  partition : ∀ u, (parts u).flatten.Perm (A.fibre d u)
  fixed : ∀ u o, o ∈ parts u → ∀ w ∈ o, twoWord w.tail = true → o.length = 1
  inversion : ∀ u, u + u = 0 → ∀ o ∈ parts u, (o.map (List.map Neg.neg)).Perm o

variable {A : Alphabet G} {d : Nat}

def capacity (B : A.Fibres d) (u : G) : Nat :=
  ((B.parts u).map (fun o => (o.length+1)/2)).sum

private theorem fixed_iff (w : List G) : w.map Neg.neg = w ↔ twoWord w = true := by
  induction w with
  | nil => simp [twoWord]
  | cons x w ih =>
    have e : -x = x ↔ x + x = 0 := by
      constructor
      · intro h
        have e := AddCommGroup.neg_add_cancel x
        rw [h] at e
        exact e
      · intro h
        calc
          -x = -x + 0 := (AddCommMonoid.add_zero _).symm
          _ = -x + (x + x) := by rw [h]
          _ = x := by rw [← AddCommMonoid.add_assoc, AddCommGroup.neg_add_cancel,
            AddCommMonoid.zero_add]
    simp only [List.map_cons,List.cons.injEq,ih,e]
    simp [twoWord,two]

private theorem idx_ne {α : Type} [DecidableEq α] (l : List α) (x y : α)
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : l.idxOf x ≠ l.idxOf y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases h : a = x
    · subst a
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr hne]
    by_cases k : a = y
    · subst a
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr h]
    have t := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))
      ((List.mem_cons.mp hy).resolve_left (Ne.symm k))
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr k,t]

/-- A finite list permuted by a fixed-point-free involution has even length.
The comparison of first positions picks one member of each pair. -/
private theorem even_length {α : Type} [DecidableEq α] (o : List α) (f : α → α)
    (inv : ∀ x, f (f x) = x) (p : (o.map f).Perm o)
    (free : ∀ x ∈ o, f x ≠ x) : o.length % 2 = 0 := by
  let first := fun x => decide (o.idxOf x < o.idxOf (f x))
  have hc := List.Perm.countP_eq first p
  rw [List.countP_map] at hc
  have e : o.countP (first ∘ f) = o.countP (fun x => decide ¬first x = true) := by
    apply List.countP_congr
    intro x hx
    have hy := p.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hne := idx_ne o (f x) x hy hx (free x hx)
    simp only [Function.comp_apply,first,inv,decide_eq_true_eq]
    omega
  have he := List.length_eq_countP_add_countP (l:=o) first
  omega

private theorem odd_count (B : A.Fibres d) (u : G) (hu : u + u = 0)
    (o : List (List G)) (ho : o ∈ B.parts u) :
    o.countP (fun w => twoWord w.tail) = o.length % 2 := by
  by_cases ht : ∃ w ∈ o, twoWord w.tail = true
  · obtain ⟨w,hw,ht⟩ := ht
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (B.fixed u o ho w hw ht)
    have e : w = v := List.mem_singleton.mp hw
    subst w
    simp [ht]
  · have he : ∀ w ∈ o, ¬twoWord w.tail = true := fun w hw h => ht ⟨w,hw,h⟩
    rw [List.countP_eq_zero.mpr he]
    symm
    apply even_length o (List.map Neg.neg) _ (B.inversion u hu o ho)
    · intro w hw hfix
      have hv := (B.partition u).mem_iff.mp (List.mem_flatten.mpr ⟨o,ho,hw⟩)
      have hs := beq_iff_eq.mp (List.mem_filter.mp hv).2
      exact he w hw ((tail_iff w (by rw [hs,hu])).mpr ((fixed_iff w).mp hfix))
    · intro w
      simp only [List.map_map,Function.comp_def,AddCommGroup.neg_neg]
      exact List.map_id _

private theorem count_le_parity (B : A.Fibres d) (u : G)
    (o : List (List G)) (ho : o ∈ B.parts u) :
    o.countP (fun w => twoWord w.tail) ≤ o.length % 2 := by
  by_cases ht : ∃ w ∈ o, twoWord w.tail = true
  · obtain ⟨w,hw,ht⟩ := ht
    have hh := B.fixed u o ho w hw ht
    have hc := List.countP_le_length (l:=o) (p:=fun w => twoWord w.tail)
    omega
  · rw [List.countP_eq_zero.mpr (fun w hw h => ht ⟨w,hw,h⟩)]
    exact Nat.zero_le _

private theorem capacity_sum (B : A.Fibres d) (u : G) :
    A.count d u + A.tailCount d u ≤ 2 * capacity B u ∧
      (u + u = 0 → 2 * capacity B u = A.count d u + A.tailCount d u) := by
  have e : A.count d u = (B.parts u).flatten.length := by
    rw [(B.partition u).length_eq]
    exact List.countP_eq_length_filter
  rw [e,tailCount,← List.Perm.countP_eq _ (B.partition u),capacity]
  generalize ho : B.parts u = os
  have sub : ∀ o ∈ os, o ∈ B.parts u := by rw [ho]; simp
  clear ho
  induction os with
  | nil => simp
  | cons o os ih =>
    have hm := sub o (by simp)
    have hc := count_le_parity B u o hm
    have hi := ih (fun v hv => sub v (List.mem_cons.mpr (.inr hv)))
    simp only [List.flatten_cons,List.length_append,List.countP_append,List.map_cons,List.sum_cons]
    constructor
    · omega
    · intro hu
      have he := odd_count B u hu o hm
      have hh := hi.2 hu
      omega

theorem orbit_lower (B : A.Fibres d) (u : G) :
    A.count d u + A.tailCount d u ≤ 2 * capacity B u :=
  (capacity_sum B u).1

theorem orbit_exact (B : A.Fibres d) (u : G) (hu : u + u = 0) :
    2 * capacity B u = A.count d u + A.tailCount d u :=
  (capacity_sum B u).2 hu

end Alphabet
namespace Alphabet
variable [DecidableEq G] {A : Alphabet G} {d : Nat}

/-- If d is odd then zero minimizes the rational orbit sum. -/
theorem odd_minimum (B : A.Fibres d) (hd : d % 2 = 1) (s : Nat) :
    (∀ u, s ≤ capacity B u) ↔
    2 * s ≤ A.count d 0 + A.tailCount d 0 := by
  have h₀ := orbit_exact B 0 (AddCommMonoid.add_zero _)
  constructor
  · intro h
    have := h 0
    omega
  · intro h u
    by_cases hu : u = 0
    · subst u
      omega
    have hc := orbit_lower B u
    have gap := A.count_gap d u hu
    rw [sign,if_neg (by omega)] at gap
    by_cases ht : u + u = 0
    · have hg := A.tail_gap d u hu ht
      rw [sign,if_neg (by omega)] at hg
      omega
    · cases d with
      | zero => omega
      | succ d =>
        have hg := A.tail_outside d u ht
        have hr := A.tail_recurrence d 0 (AddCommMonoid.add_zero _)
        omega

/-- If d is positive and even, any nonzero self-inverse frequency
minimizes the rational orbit sum, provided one exists. -/
theorem even_minimum (B : A.Fibres d) (hd : 0 < d) (he : d % 2 = 0)
    (v : G) (hv : v ≠ 0) (ht : v + v = 0) (s : Nat) :
    (∀ u, s ≤ capacity B u) ↔
    2 * s ≤ A.count d v + A.tailCount d v := by
  have h₀ := orbit_exact B v ht
  constructor
  · intro h
    have := h v
    omega
  · intro h u
    have hc := orbit_lower B u
    have gap := A.count_gap d v hv
    have gg := A.tail_gap d v hv ht
    rw [sign,if_pos he] at gap gg
    by_cases hu : u = 0
    · subst u
      omega
    have hh := A.count_gap d u hu
    rw [sign,if_pos he] at hh
    by_cases hs : u + u = 0
    · have hg := A.tail_gap d u hu hs
      rw [sign,if_pos he] at hg
      omega
    · cases d with
      | zero => omega
      | succ d =>
        have hg := A.tail_outside d u hs
        have hr := A.tail_recurrence d v ht
        omega

/-- If there is no nonzero self-inverse frequency, in even degree the
minimum is exactly (t+1)/2 where t counts tuples at a nonzero frequency.
Integrality alone supplies the extra unit in the lower bound. -/
theorem even_minimum_no_two (B : A.Fibres d) (hd : 0 < d) (he : d % 2 = 0)
    (hn : ∀ x : G, x + x = 0 → x = 0) (v : G) (hv : v ≠ 0) (s : Nat) :
    (∀ u, s ≤ capacity B u) ↔ 2 * s ≤ A.count d v + 1 := by
  have hz : A.letters.countP two = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx h
    exact (A.mem x).mp hx (hn x (of_decide_eq_true h))
  have ht := A.tail_formula d 0 (AddCommMonoid.add_zero _)
  simp only [hz,Int.natCast_zero,Int.zero_pow (by omega : d ≠ 0),if_true,
    Int.zero_add,Int.one_mul,Int.mul_zero] at ht
  have h₀ := orbit_exact B 0 (AddCommMonoid.add_zero _)
  have gap := A.count_gap d v hv
  rw [sign,if_pos he] at gap
  constructor
  · intro h
    have := h 0
    omega
  · intro h u
    by_cases hu : u = 0
    · subst u
      omega
    have hc := orbit_lower B u
    have hh := A.count_gap d u hu
    rw [sign,if_pos he] at hh
    omega

/-- In a cyclic character group at most one nonzero letter is killed
by two. This hypothesis alone implies that the minimum of the orbit
sums is the ceiling of half the minimum tuple count. -/
theorem cyclic_minimum (B : A.Fibres d) (hd : 0 < d)
    (hc : A.letters.countP two ≤ 1) (v : G) (hv : v ≠ 0) (s : Nat) :
    (∀ u, s ≤ capacity B u) ↔
    s ≤ ((if d % 2 = 0 then A.count d v else A.count d 0) + 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one d with he | he
  · rw [if_pos he]
    by_cases hz : A.letters.countP two = 0
    · have hn : ∀ x : G, x + x = 0 → x = 0 := by
        intro x hx
        apply Classical.byContradiction
        intro h
        exact List.countP_eq_zero.mp hz x ((A.mem x).mpr h) (by simp [two,hx])
      rw [even_minimum_no_two B hd he hn v hv]
      omega
    · have h₁ : A.letters.countP two = 1 := by omega
      obtain ⟨u,hu,ht⟩ := List.countP_pos_iff.mp
        (show 0 < A.letters.countP two by omega)
      have hu' := (A.mem u).mp hu
      have ht' : u + u = 0 := of_decide_eq_true ht
      have htail := A.tail_formula d u ht'
      rw [h₁, Int.natCast_one, Int.one_pow, sign, if_pos he, if_neg hu'] at htail
      change (2 : Int) * (A.tailCount d u : Int) = 0 at htail
      have hpar := orbit_exact B u ht'
      have hgap := A.count_gap d u hu'
      have hgap' := A.count_gap d v hv
      rw [even_minimum B hd he u hu' ht']
      omega
  · rw [if_neg (by omega : d % 2 ≠ 0), odd_minimum B he]
    have htail := A.tail_formula d 0 (AddCommMonoid.add_zero _)
    have hpar := orbit_exact B 0 (AddCommMonoid.add_zero _)
    rw [sign, if_neg (by omega : d % 2 ≠ 0), if_pos rfl] at htail
    by_cases hz : A.letters.countP two = 0
    · rw [hz, Int.natCast_zero, Int.zero_pow (by omega : d ≠ 0)] at htail
      change (1 : Int) * (A.tailCount d 0 : Int) = 0 at htail
      omega
    · rw [show A.letters.countP two = 1 by omega, Int.natCast_one, Int.one_pow] at htail
      change (2 : Int) * (A.tailCount d 0 : Int) = 0 at htail
      omega

#print axioms tail_recurrence
#print axioms tail_outside
#print axioms tail_formula
#print axioms orbit_lower
#print axioms orbit_exact
#print axioms odd_minimum
#print axioms even_minimum
#print axioms even_minimum_no_two
#print axioms cyclic_minimum

end Alphabet

end TensorFrequency
