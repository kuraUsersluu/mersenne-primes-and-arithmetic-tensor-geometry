import CyclicWords

/-!
# Fixed restrictions of every power of a centered cyclic group tensor

On each of the three axes take every nonzero residue once. For a given
target c the array has entries 1[x+y+z=c] − 1/m. The d-th tensor power
has rows indexed by words of length d in the nonzero residues. Its entries
are products at the same target c. In FromPower the three linear maps may
mix all words, but are chosen once for all c.

The proof expands these entries in the product character basis, uses an
explicit dual basis to prescribe arbitrary rows, and groups the words
according to their frequencies. The rank test then follows from the
finite Fourier criterion. No hypothesis about a product basis is needed.
-/

namespace TensorFrequency.CyclicRoot
open Lean.Grind
attribute [local instance] residueGroup Semiring.natCast

variable {F : Type} [Field F] {n : Nat}

/-- Product tensor entry on the three words. Only words of the same
length occur in the sums below. -/
def powerEntry (c : Fin (n+1)) : Word n → Word n → Word n → F
  | [], [], [] => 1
  | x::xs, y::ys, z::zs =>
    ((if x+y+z = c then 1 else 0) - ((n+1:Nat) : F)⁻¹) * powerEntry c xs ys zs
  | _, _, _ => 0

/-- Tensor product of a matrix, with the same convention on lengths. -/
def matrixEntry (p : Fin (n+1) → Fin (n+1) → F) : Word n → Word n → F
  | [], [] => 1
  | u::us, x::xs => p u x * matrixEntry p us xs
  | _, _ => 0

private theorem remove_first {d : Nat} {x : Word n} (hx : x ∈ (alphabet n).words (d+1)) :
    ∃ i : Fin n, ∃ xs ∈ (alphabet n).words d, x = i.succ :: xs := by
  rw [Alphabet.words,List.mem_flatMap] at hx
  obtain ⟨xs,hxs,h⟩ := hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨i,xs,hxs,rfl⟩

private theorem pull_constant (a : F) (f : Fin n → F) :
    total n (fun i => a * f i) = a * total n f := by
  rw [← sumOn.range, ← sumOn.range, sumOn.mul]

variable (s : CyclicRoot F (n+1))

def basisPower (u x : Word n) : F := matrixEntry s.character u x

def dualPower (u x : Word n) : F :=
  matrixEntry (fun i j => ((n+1:Nat) : F)⁻¹ * ((s.character i j)⁻¹ - 1)) u x

theorem basis_dual_power (d : Nat) (u v : Word n)
    (hu : u ∈ (alphabet n).words d) (hv : v ∈ (alphabet n).words d) :
    sumOn ((alphabet n).words d) (fun x => s.basisPower u x * s.dualPower v x) =
      if u = v then 1 else 0 := by
  induction d generalizing u v with
  | zero =>
    simp [Alphabet.words] at hu hv
    subst u v
    simp only [Alphabet.words, sumOn.cons, sumOn.nil, basisPower, dualPower,
      matrixEntry, Semiring.mul_one, AddCommMonoid.add_zero, if_true]
  | succ d ih =>
    obtain ⟨i,u,hu',rfl⟩ := remove_first hu
    obtain ⟨j,v,hv',rfl⟩ := remove_first hv
    rw [sumOn.words]
    have step (x : Word n) :
        total n (fun k => s.basisPower (i.succ :: u) (k.succ :: x) *
          s.dualPower (j.succ :: v) (k.succ :: x)) =
        (if i = j then 1 else 0) * (s.basisPower u x * s.dualPower v x) := by
      rw [← s.basis_dual, CommSemiring.mul_comm, ← pull_constant]
      apply congrArg (total n)
      funext k
      simp only [basisPower, dualPower, matrixEntry, basis, dual]
      grind
    simp only [step, ← sumOn.mul, ih u v hu' hv', List.cons.injEq, Fin.succ_inj]
    by_cases he : i = j <;> simp [he,Semiring.zero_mul,Semiring.one_mul]

/-- The coefficient of a word includes the factor m^(-d) and the
inverse of the character at its total frequency. -/
theorem power_expansion (c : Fin (n+1)) (d : Nat) (x y z : Word n)
    (hx : x ∈ (alphabet n).words d) (hy : y ∈ (alphabet n).words d)
    (hz : z ∈ (alphabet n).words d) :
    powerEntry c x y z = sumOn ((alphabet n).words d) (fun u =>
      (s.character u.sum c)⁻¹ * ((((n+1:Nat) : F)⁻¹)^d *
      s.basisPower u x * s.basisPower u y * s.basisPower u z)) := by
  induction d generalizing x y z with
  | zero =>
    simp [Alphabet.words] at hx hy hz
    subst x y z
    simp only [powerEntry, Alphabet.words, sumOn.cons, sumOn.nil, List.sum_nil,
      basisPower, matrixEntry, character, Fin.val_zero, Nat.zero_mul, Semiring.pow_zero,
      Field.inv_one, Semiring.mul_one, AddCommMonoid.add_zero]
  | succ d ih =>
    obtain ⟨i,x,hx',rfl⟩ := remove_first hx
    obtain ⟨j,y,hy',rfl⟩ := remove_first hy
    obtain ⟨k,z,hz',rfl⟩ := remove_first hz
    rw [powerEntry, s.centered, ih x y z hx' hy' hz', sumOn.mul, sumOn.words]
    apply sumOn.congr
    intro u _
    rw [CommSemiring.mul_comm, ← pull_constant]
    apply congrArg (total n)
    funext v
    rw [List.sum_cons, s.character_symm (v.succ + u.sum) c, s.character_add, Field.inv_mul,
      s.character_symm c v.succ, s.character_symm c u.sum, Semiring.pow_succ]
    simp only [basisPower, matrixEntry]
    grind

#print axioms basis_dual_power
#print axioms power_expansion

/-! ## The same three matrices for all targets -/

/-- One output entry on the character column indexed by u. -/
def powerRow (d : Nat) (a : Word n → F) (u : Word n) :=
  sumOn ((alphabet n).words d) (fun x => a x * s.basisPower u x)

theorem power_row_inverse (d : Nat) (a : Word n → F) (u : Word n)
    (hu : u ∈ (alphabet n).words d) :
    s.powerRow d (fun x => sumOn ((alphabet n).words d) (fun v => a v * s.dualPower v x)) u =
      a u := by
  unfold powerRow
  have he (x : Word n) :
      sumOn ((alphabet n).words d) (fun v => a v * s.dualPower v x) * s.basisPower u x =
      sumOn ((alphabet n).words d) (fun v => a v * (s.basisPower u x * s.dualPower v x)) := by
    rw [CommSemiring.mul_comm, sumOn.mul]
    apply sumOn.congr
    intro v _
    grind
  simp only [he]
  rw [sumOn.commute _ _ (fun x v => a v * (s.basisPower u x * s.dualPower v x))]
  refine Eq.trans ?_ (sumOn.select _ ((alphabet n).nodup_words d) u hu a)
  apply sumOn.congr
  intro v hv
  rw [← sumOn.mul, s.basis_dual_power d u v hu hv]
  split <;> simp only [Semiring.mul_one, Semiring.mul_zero]

private theorem distribute_power (d : Nat) (a f : Word n → F) :
    sumOn ((alphabet n).words d) (fun x =>
      a x * sumOn ((alphabet n).words d) (fun u => f u * s.basisPower u x)) =
    sumOn ((alphabet n).words d) (fun u => f u * s.powerRow d a u) := by
  simp only [sumOn.mul, powerRow]
  rw [sumOn.commute _ _ (fun x u => a x * (f u * s.basisPower u x))]
  apply sumOn.congr
  intro u _
  apply sumOn.congr
  intro x _
  grind

/-- Apply a row to each leg of the tensor power. -/
def contraction (d : Nat) (a b e : Word n → F) (c : Fin (n+1)) : F :=
  sumOn ((alphabet n).words d) (fun x =>
    a x * sumOn ((alphabet n).words d) (fun y =>
    b y * sumOn ((alphabet n).words d) (fun z => e z * powerEntry c x y z)))

theorem apply_power_rows (d : Nat) (a b e : Word n → F) (c : Fin (n+1)) :
    contraction d a b e c =
      sumOn ((alphabet n).words d) (fun u => (s.character u.sum c)⁻¹ *
        ((((n+1:Nat) : F)⁻¹)^d * s.powerRow d a u * s.powerRow d b u * s.powerRow d e u)) := by
  let L := (alphabet n).words d
  let w := fun u : Word n => (s.character u.sum c)⁻¹ * (((n+1:Nat) : F)⁻¹)^d
  have he (x y : Word n) (hx : x ∈ L) (hy : y ∈ L) :
      sumOn L (fun z => e z * powerEntry c x y z) =
      sumOn L (fun u => w u * s.powerRow d e u * s.basisPower u x * s.basisPower u y) := by
    calc
      _ = sumOn L (fun z => e z *
          sumOn L (fun u => w u * s.basisPower u x * s.basisPower u y * s.basisPower u z)) := by
        apply sumOn.congr
        intro z hz
        rw [s.power_expansion c d x y z hx hy hz]
        simp only [w, L, Semiring.mul_assoc]
      _ = _ := by
        rw [s.distribute_power d e (fun u => w u * s.basisPower u x * s.basisPower u y)]
        apply sumOn.congr
        intro u _
        grind
  have hb (x : Word n) (hx : x ∈ L) :
      sumOn L (fun y => b y * sumOn L (fun z => e z * powerEntry c x y z)) =
      sumOn L (fun u => w u * s.powerRow d e u * s.powerRow d b u * s.basisPower u x) := by
    calc
      _ = sumOn L (fun y => b y *
          sumOn L (fun u => w u * s.powerRow d e u * s.basisPower u x * s.basisPower u y)) := by
        apply sumOn.congr
        intro y hy
        rw [he x y hx hy]
      _ = _ := by
        rw [s.distribute_power d b (fun u => w u * s.powerRow d e u * s.basisPower u x)]
        apply sumOn.congr
        intro u _
        grind
  calc
    _ = sumOn L (fun x => a x *
        sumOn L (fun u => w u * s.powerRow d e u * s.powerRow d b u * s.basisPower u x)) := by
      apply sumOn.congr
      intro x hx
      rw [hb x hx]
    _ = _ := by
      rw [s.distribute_power d a (fun u => w u * s.powerRow d e u * s.powerRow d b u)]
      apply sumOn.congr
      intro u _
      dsimp only [w]
      grind

variable {X Y Z : Type}

/-- Each row is a function of the original residue word on its axis.
The maps have no dependence on c. -/
def FromPower (d : Nat) (W : Fin (n+1) → Tensor F X Y Z) : Prop :=
  ∃ (A : X → Word n → F) (B : Y → Word n → F) (C : Z → Word n → F),
    ∀ c i j k, W c i j k = contraction d (A i) (B j) (C k) c

#print axioms power_row_inverse
#print axioms apply_power_rows

/-! ## Independent choices at every frequency -/

private def columns (d : Nat) (A : X → Word n → F) (u : Fin (n+1))
    (j : Fin (fibre d u).length) (i : X) : F :=
  s.powerRow d (A i) ((fibre d u).get j)

private theorem columns_onto (d : Nat)
    (P : (u : Fin (n+1)) → Fin (fibre d u).length → X → F) :
    ∃ A, s.columns d A = P := by
  obtain ⟨a,ha⟩ := prescribe d (fun _ => 0) P
  let A := fun i x => sumOn ((alphabet n).words d) (fun v => a v i * s.dualPower v x)
  refine ⟨A,?_⟩
  funext u j i
  have h := (List.mem_filter.mp (List.get_mem (fibre d u) j)).1
  exact (s.power_row_inverse d (fun v => a v i) _ h).trans (congrFun (ha u j) i)

private theorem grouped_contraction (d : Nat) (A : X → Word n → F)
    (B : Y → Word n → F) (C : Z → Word n → F) (c : Fin (n+1)) (i : X) (j : Y) (k : Z) :
    contraction d (A i) (B j) (C k) c =
      total (n+1) (fun u => s.transform.synthesis c u *
        total (fibre d u).length (fun a => (((n+1:Nat) : F)⁻¹)^d *
          s.columns d A u a i * s.columns d B u a j * s.columns d C u a k)) := by
  rw [s.apply_power_rows, group_words d (fun u v => (s.character u c)⁻¹ *
    ((((n+1:Nat) : F)⁻¹)^d * s.powerRow d (A i) v * s.powerRow d (B j) v *
        s.powerRow d (C k) v))]
  apply congrArg (total (n+1))
  funext u
  rw [pull_constant]
  rfl

theorem power_in_character_basis (d : Nat) (W : Fin (n+1) → Tensor F X Y Z) :
    FromPower d W ↔ Restricts s.transform (fun u => (fibre d u).length)
      (fun _ _ => (((n+1:Nat) : F)⁻¹)^d) W := by
  constructor
  · rintro ⟨A,B,C,h⟩
    exact ⟨s.columns d A, s.columns d B, s.columns d C,
      fun c i j k => (h c i j k).trans (s.grouped_contraction d A B C c i j k)⟩
  · rintro ⟨P,Q,R,h⟩
    obtain ⟨A,rfl⟩ := s.columns_onto d P
    obtain ⟨B,rfl⟩ := s.columns_onto d Q
    obtain ⟨C,rfl⟩ := s.columns_onto d R
    exact ⟨A,B,C,fun c i j k => (h c i j k).trans (s.grouped_contraction d A B C c i j k).symm⟩

/-- The frequency rank criterion for all powers of one cyclic coordinate,
starting from the actual arrays and fixed matrices on the residue axes. -/
theorem power_restriction_iff (d : Nat) (W : Fin (n+1) → Tensor F X Y Z) :
    FromPower d W ↔ ∀ u, RankLE ((alphabet n).count d u) (coefficient s.transform W u) := by
  rw [s.power_in_character_basis d W,
    fixed_restriction_iff _ _ _ (fun _ _ h => s.size (Field.inv_eq_zero_iff.mp
      (Field.of_pow_eq_zero _ _ h)))]
  simp only [fibre_length]

include s in
/-- The largest diagonal supported at a prescribed target is the least
cardinality of a frequency fibre. -/
theorem power_diagonal_iff (d : Nat) (c₀ v : Fin (n+1)) (hv : v ≠ 0) (t : Nat) :
    FromPower d (fun c => diagonal (if c₀ = c then (1:F) else 0) t) ↔
      t ≤ if d % 2 = 0 then (alphabet n).count d v else (alphabet n).count d 0 := by
  rw [s.power_in_character_basis d,
    s.indicator_iff _ _ (fun _ _ h => s.size (Field.inv_eq_zero_iff.mp (Field.of_pow_eq_zero _ _ h))),
    ← (alphabet n).minimum d t v hv]
  simp only [fibre_length]

#print axioms power_in_character_basis
#print axioms power_restriction_iff
#print axioms power_diagonal_iff

private theorem parity (d : Nat) : (-1 : Int) ^ d = if d % 2 = 0 then 1 else -1 := by
  have h : (-1 : Int) ^ (2*(d/2)) = 1 := by
    rw [Int.pow_mul, show (-1 : Int) ^ 2 = 1 by decide, Int.one_pow]
  have h' := Int.pow_add (-1) (2*(d/2)) (d%2)
  rw [show 2*(d/2) + d%2 = d by omega,h,Int.one_mul] at h'
  rw [h']
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]

private theorem bound {a b c : Nat} (h : (n+1)*a + b = c) (t : Nat) :
    t ≤ a ↔ (n+1)*t + b ≤ c := by
  rw [← h, Nat.add_le_add_iff_right]
  exact ⟨Nat.mul_le_mul_left _, fun le => Nat.le_of_mul_le_mul_left le (Nat.succ_pos _)⟩

include s in
/-- The size formula for a group of order m = n+1 ≥ 2, with denominators cleared. -/
theorem power_size_iff (hn : 0 < n) (d : Nat) (c₀ : Fin (n+1)) (t : Nat) :
    FromPower d (fun c => diagonal (if c₀ = c then (1:F) else 0) t) ↔
      (n+1)*t + (if d % 2 = 0 then 1 else n) ≤ n^d := by
  let v := (⟨0,hn⟩ : Fin n).succ
  have hv : v ≠ 0 := Fin.succ_ne_zero _
  rw [s.power_diagonal_iff d c₀ v hv t]
  apply bound
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]
  by_cases hd : d % 2 = 0
  · have h := (alphabet n).count_formula d v
    rw [size_alphabet, parity, if_pos hd, if_neg hv] at h
    rw [if_pos hd, if_pos hd, h]
    omega
  · have h := (alphabet n).count_formula d 0
    rw [size_alphabet, parity, if_neg hd, if_pos rfl] at h
    rw [if_neg hd, if_neg hd, h]
    omega

include s in
/-- Two copies yield a diagonal of size at most m−2 at any prescribed target. -/
theorem two_copies (hn : 0 < n) (c₀ : Fin (n+1)) (t : Nat) :
    FromPower 2 (fun c => diagonal (if c₀ = c then (1:F) else 0) t) ↔ t ≤ n-1 := by
  rw [s.power_size_iff hn, if_pos (by decide : 2 % 2 = 0)]
  apply Iff.symm
  apply bound
  cases n with
  | zero => omega
  | succ a =>
    rw [Nat.add_sub_cancel, Nat.pow_two]
    grind

#print axioms power_size_iff
#print axioms two_copies

/-! ## A constant diagonal summand -/

/-- Diagonal with weights w on the consecutive entries. -/
def weighted {l : Nat} (w : Fin l → F) : Tensor F (Fin l) (Fin l) (Fin l) :=
  fun i j k => if i = j ∧ j = k then w i else 0

private theorem select_index {l : Nat} (i : Fin l) (f : Fin l → F) :
    total l (fun a => if i = a then f a else 0) = f i := by
  rw [← sumOn.range, sumOn.select _ (unique_range _) _ (List.mem_finRange _) f]

private theorem zero_sum (l : Nat) : total l (fun _ => (0 : F)) = 0 := by
  rw [← sumOn.range, sumOn.zero]

/-- The first k weights are nonzero, and the rest vanish. Restriction to
the first k rows on all axes and scaling the first axis give the lower bound. -/
theorem weighted_rank_iff {k l : Nat} (hl : k ≤ l) (w : Fin l → F)
    (hw : ∀ i, w i ≠ 0 ↔ i.val < k) (r : Nat) :
    RankLE r (weighted w) ↔ k ≤ r := by
  constructor
  · rintro ⟨P,Q,R,h⟩
    let e : Fin k → Fin l := Fin.castLE hl
    have he (i j : Fin k) : e i = e j ↔ i = j := by
      exact ⟨fun hij => Fin.ext (congrArg (@Fin.val l) hij), congrArg e⟩
    apply (diagonal_rank_iff (1:F) (Ne.symm Field.zero_ne_one) r k).mp
    refine ⟨fun a i => (w (e i))⁻¹ * P a (e i),fun a j => Q a (e j),
      fun a b => R a (e b),?_⟩
    intro i j b
    have hh := h (e i) (e j) (e b)
    simp only [Semiring.mul_assoc] at hh ⊢
    rw [pull_constant, ← hh]
    simp only [weighted, diagonal, he]
    split
    · exact (Field.inv_mul_cancel ((hw (e i)).mpr i.isLt)).symm
    · exact (Semiring.mul_zero _).symm
  · intro hr
    let D := fun (a : Fin r) (i : Fin l) => if i.val = a.val then (1:F) else 0
    refine ⟨fun a i => if i.val = a.val then w i else 0, D, D, ?_⟩
    intro i j b
    by_cases hi : i.val < k
    · let u : Fin r := ⟨i.val,Nat.lt_of_lt_of_le hi hr⟩
      let f := fun a => w i * D a j * D a b
      have ha (a : Fin r) :
          (if i.val = a.val then w i else 0) * D a j * D a b =
          if u = a then f a else 0 := by
        have hu : i.val = a.val ↔ u = a :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp only [hu]
        split <;> simp only [f,Semiring.zero_mul]
      simp only [ha,select_index,f,D,u,weighted]
      have eq (a : Fin l) : a.val = i.val ↔ a = i := ⟨Fin.ext,congrArg Fin.val⟩
      simp only [eq]
      split <;> split <;> split <;> grind
    · have hz : w i = 0 := Classical.byContradiction (fun h => hi ((hw i).mp h))
      simp only [weighted,hz,ite_self,Semiring.zero_mul,zero_sum]

#print axioms weighted_rank_iff

/-- A diagonal of size t at one specified target, followed by a diagonal
of size k at every target. Both blocks can be empty. -/
def withConstant (c₀ : Fin (n+1)) (t k : Nat) (c : Fin (n+1)) :
    Tensor F (Fin (t+k)) (Fin (t+k)) (Fin (t+k)) :=
  weighted (fun i => if i.val < t then (if c₀ = c then 1 else 0) else 1)

theorem constant_coefficient (c₀ : Fin (n+1)) (t k : Nat) (u : Fin (n+1)) :
    coefficient s.transform (withConstant c₀ t k) u =
      weighted (fun i => if i.val < t then s.transform.analysis u c₀ else
        (if u = 0 then 1 else 0)) := by
  funext i j b
  unfold coefficient withConstant weighted
  by_cases he : i = j ∧ j = b
  · simp only [if_pos he]
    by_cases ht : i.val < t
    · simp only [if_pos ht]
      have h (c : Fin (n+1)) :
          s.transform.analysis u c * (if c₀ = c then 1 else 0) =
          if c₀ = c then s.transform.analysis u c else 0 := by
        split <;> simp only [Semiring.mul_one, Semiring.mul_zero]
      simp only [h,select_index]
    · simp only [if_neg ht, Semiring.mul_one]
      have h := s.transform.at_frequency u 0
      have hs (c : Fin (n+1)) : s.transform.synthesis c 0 = 1 := by
        simp only [transform,character,Fin.val_zero,Nat.zero_mul,Semiring.pow_zero,Field.inv_one]
      simpa only [hs,Semiring.mul_one] using h
  · simp only [if_neg he,Semiring.mul_zero,zero_sum]

include s in
/-- Every frequency carries the t moving entries. Only the principal
frequency has to carry the k additional constant entries. -/
theorem with_constant_iff (d : Nat) (c₀ : Fin (n+1)) (t k : Nat) :
    FromPower (F:=F) d (withConstant c₀ t k) ↔
      ∀ u, t + (if u = 0 then k else 0) ≤ (alphabet n).count d u := by
  rw [s.power_restriction_iff]
  apply forall_congr'
  intro u
  rw [s.constant_coefficient]
  apply weighted_rank_iff
  · split <;> omega
  · intro i
    have h := s.analysis_nonzero u c₀
    by_cases hu : u = 0
    · rw [if_pos hu, if_pos hu]
      split
      · exact iff_of_true h i.isLt
      · exact iff_of_true (Ne.symm Field.zero_ne_one) i.isLt
    · rw [if_neg hu, if_neg hu]
      simp only [Nat.add_zero]
      split
      · exact iff_of_true h ‹_›
      · exact iff_of_false (fun hz => hz rfl) ‹_›

#print axioms constant_coefficient
#print axioms with_constant_iff

include s in
/-- If d is even, the principal frequency has one more term than a
smallest fibre. If d is odd, it is itself a smallest fibre. -/
theorem constant_tradeoff (hn : 0 < n) (d : Nat) (c₀ : Fin (n+1)) (t k : Nat) :
    FromPower (F:=F) d (withConstant c₀ t k) ↔
      FromPower d (fun c => diagonal (if c₀ = c then (1:F) else 0)
        (t + (k - (if d % 2 = 0 then 1 else 0)))) := by
  let v := (⟨0,hn⟩ : Fin n).succ
  have hv : v ≠ 0 := Fin.succ_ne_zero _
  rw [s.with_constant_iff, s.power_diagonal_iff d c₀ v hv]
  have hgap := (alphabet n).count_gap d v hv
  rw [parity] at hgap
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h v
    rw [if_pos rfl] at h₀
    rw [if_neg hv] at h₁
    by_cases hd : d % 2 = 0 <;> simp only [hd, if_true, if_false] at hgap ⊢ <;> omega
  · intro h u
    by_cases hu : u = 0
    · subst u
      rw [if_pos rfl]
      by_cases hd : d % 2 = 0 <;> simp only [hd, if_true, if_false] at hgap h <;> omega
    · rw [if_neg hu]
      have h' := (alphabet n).count_gap d u hu
      rw [parity] at h'
      by_cases hd : d % 2 = 0 <;> simp only [hd, if_true, if_false] at hgap h h' <;> omega

include s in
/-- For two copies the two bounds are t ≤ m−2 and t+k ≤ m−1. -/
theorem two_copies_with_constant (hn : 0 < n) (c₀ : Fin (n+1)) (t k : Nat) :
    FromPower (F:=F) 2 (withConstant c₀ t k) ↔ t ≤ n-1 ∧ t+k ≤ n := by
  rw [s.constant_tradeoff hn, s.two_copies hn, if_pos (by decide : 2 % 2 = 0)]
  omega

include s in
theorem one_copy_with_constant (hn : 0 < n) (c₀ : Fin (n+1)) (t k : Nat) :
    FromPower (F:=F) 1 (withConstant c₀ t k) ↔ t = 0 ∧ k = 0 := by
  rw [s.constant_tradeoff hn, s.power_size_iff hn, if_neg (by decide : ¬1 % 2 = 0),
    if_neg (by decide : ¬1 % 2 = 0), Nat.pow_one, ← bound (n:=n) (a:=0) (b:=n) (c:=n) (by simp)]
  omega

/-- For the group of order two the only nonzero output of this form
is one constant entry, and it requires even d. -/
theorem order_two_with_constant (s : CyclicRoot F (1+1)) (d : Nat)
    (c₀ : Fin (1+1)) (t k : Nat) :
    FromPower (F:=F) d (withConstant c₀ t k) ↔ t = 0 ∧ k ≤ if d % 2 = 0 then 1 else 0 := by
  rw [s.constant_tradeoff (by decide), s.power_size_iff (by decide), Nat.one_pow]
  split <;> omega

#print axioms constant_tradeoff
#print axioms two_copies_with_constant
#print axioms one_copy_with_constant
#print axioms order_two_with_constant

end TensorFrequency.CyclicRoot
