import TensorFrequency

/-!
# The cyclic Fourier transform and the centered group tensor

Take a primitive m-th root ζ in a field in which m is invertible.
Identify the cyclic group and its character group with residues 0,…,m−1.
The analysis kernel at (u,c) is ζ^(uc)/m. Synthesis uses ζ^(−uc).
All sums use counting measure.
-/
namespace TensorFrequency
open Lean.Grind

attribute [local instance] Semiring.natCast

variable {F : Type} [Field F] {m : Nat}

/-- The size is invertible, and ζ has exact order m. -/
structure CyclicRoot (F : Type) [Field F] (m : Nat) where
  ζ : F
  size : (m : F) ≠ 0
  periodic : ζ^m = 1
  primitive : ∀ k : Nat, 0 < k → k < m → ζ^k ≠ 1

namespace CyclicRoot

private theorem mul_sum (a : F) (f : Fin m → F) :
    a * total m f = total m (fun j => a * f j) := by
  induction m with
  | zero => simp only [total, Semiring.mul_zero]
  | succ n ih => rw [total, total, Semiring.left_distrib, ih]

private theorem sum_const (a : F) (n : Nat) : total n (fun _ => a) = (n : F) * a := by
  induction n with
  | zero => rw [total, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih =>
    rw [total, ih, Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul,
      AddCommMonoid.add_comm]

private theorem power_mul (a : F) (j k : Nat) : a^(j*k) = (a^j)^k := by
  induction k with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ k ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

private theorem geometric (a : F) (n : Nat) :
    (a - 1) * total n (fun j => a^j.val) = a^n - 1 := by
  induction n with
  | zero => rw [total, Semiring.mul_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    have step (j : Fin n) : a ^ j.succ.val = a * a^j.val := by
      rw [Fin.val_succ, Semiring.pow_succ, CommSemiring.mul_comm]
    rw [total]
    simp only [step, ← mul_sum, Fin.val_zero, Semiring.pow_zero]
    rw [Semiring.pow_succ]
    grind

variable (r : CyclicRoot F m)

include r in
theorem positive : 0 < m := by
  have h := r.size
  apply Nat.pos_of_ne_zero
  intro he
  apply h
  rw [he, Semiring.natCast_zero]

private theorem reduce (k : Nat) : r.ζ^(k%m) = r.ζ^k := by
  calc
    _ = r.ζ^(k%m + m*(k/m)) := by
      rw [Semiring.pow_add, power_mul _ m, r.periodic, Semiring.one_pow, Semiring.mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem exponent_eq_one (k : Nat) : r.ζ^k = 1 ↔ k%m = 0 := by
  rw [← r.reduce k]
  constructor
  · intro he
    by_cases hn : k%m = 0
    · exact hn
    · exact False.elim (r.primitive _ (by omega) (Nat.mod_lt _ r.positive) he)
  · intro he
    rw [he, Semiring.pow_zero]

def character (u c : Fin m) : F := r.ζ^(u.val*c.val)

theorem character_symm (u c : Fin m) : r.character u c = r.character c u := by
  rw [character, character, Nat.mul_comm]

theorem character_nonzero (u c : Fin m) : r.character u c ≠ 0 := by
  intro hz
  have h := Field.of_pow_eq_zero _ _ hz
  have he := r.periodic
  have hm := r.positive
  have hz' : (0:F)^m = 0 := by
    rw [show m = (m-1)+1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  rw [h,hz'] at he
  exact Field.zero_ne_one he

theorem character_add (u x y : Fin m) :
    r.character u (x+y) = r.character u x * r.character u y := by
  unfold character
  rw [Fin.val_add, ← r.reduce (u.val * _), Nat.mul_mod_mod, r.reduce, Nat.mul_add, Semiring.pow_add]

private theorem inverse_character (u c : Fin m) :
    (r.character u c)⁻¹ = r.ζ^((m-u.val)*c.val) := by
  symm
  apply Field.eq_inv_of_mul_eq_one
  rw [character, ← Semiring.pow_add, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt u.isLt),
    power_mul, r.periodic, Semiring.one_pow]

private theorem root_sum (u v : Fin m) :
    total m (fun c => r.character u c * (r.character v c)⁻¹) =
      if u = v then (m : F) else 0 := by
  by_cases h : u = v
  · subst v
    simp only [if_true, Field.mul_inv_cancel (r.character_nonzero u _), sum_const, Semiring.mul_one]
  · rw [if_neg h]
    let a := r.ζ^(u.val + (m - v.val))
    have ha : a ≠ 1 := by
      intro he
      have hd := (r.exponent_eq_one _).mp he
      have hv := v.isLt
      have hu := u.isLt
      by_cases ht : u.val < v.val
      · rw [Nat.mod_eq_of_lt (by omega)] at hd
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hd
        exact h (Fin.ext (by omega))
    have he : a^m = 1 := by
      rw [show a = r.ζ^(u.val + (m-v.val)) from rfl, ← power_mul, Nat.mul_comm,
        power_mul, r.periodic, Semiring.one_pow]
    have hi (c : Fin m) : r.character u c * (r.character v c)⁻¹ = a^c.val := by
      rw [r.inverse_character, character, ← Semiring.pow_add, ← Nat.add_mul, power_mul]
    simp only [hi]
    have eq := geometric a m
    rw [he, AddCommGroup.sub_eq_zero_iff.mpr rfl] at eq
    exact (Field.of_mul_eq_zero eq).resolve_left (fun h' => ha (AddCommGroup.sub_eq_zero_iff.mp h'))

theorem at_frequency (u v : Fin m) :
    total m (fun c => ((m : F)⁻¹ * r.character u c) * (r.character v c)⁻¹) =
      if u = v then 1 else 0 := by
  simp only [Semiring.mul_assoc, ← mul_sum, r.root_sum]
  split
  · exact Field.inv_mul_cancel r.size
  · exact Semiring.mul_zero _

theorem at_target (c d : Fin m) :
    total m (fun u => (r.character u c)⁻¹ * ((m : F)⁻¹ * r.character u d)) =
      if c = d then 1 else 0 := by
  have he := r.at_frequency d c
  simp only [eq_comm (a := d) (b := c)] at he
  refine Eq.trans ?_ he
  apply congrArg (total m)
  funext u
  rw [r.character_symm u c, r.character_symm u d, CommSemiring.mul_comm]

def transform : Transform F m where
  analysis u c := (m : F)⁻¹ * r.character u c
  synthesis c u := (r.character u c)⁻¹
  at_frequency := r.at_frequency
  at_target := r.at_target

theorem analysis_nonzero (u c : Fin m) : r.transform.analysis u c ≠ 0 := by
  intro h
  rcases Field.of_mul_eq_zero h with hi | hj
  · exact r.size (Field.inv_eq_zero_iff.mp hi)
  · exact r.character_nonzero u c hj

/-- The same three matrices have to work at every target. -/
theorem indicator_iff (slots : Fin m → Nat)
    (weight : (u : Fin m) → Fin (slots u) → F) (hw : ∀ u a, weight u a ≠ 0)
    (c₀ : Fin m) (t : Nat) :
    Restricts r.transform slots weight (fun c => diagonal (if c₀ = c then 1 else 0) t) ↔
      ∀ u, t ≤ slots u :=
  indicator_diagonal_iff r.transform slots weight hw c₀ (fun u => r.analysis_nonzero u c₀) t

#print axioms at_frequency
#print axioms at_target
#print axioms analysis_nonzero
#print axioms indicator_iff

/-! ## Character expansion at one cyclic coordinate -/

private theorem sum_sub (f g : Fin m → F) :
    total m (fun i => f i - g i) = total m f - total m g := by
  induction m with
  | zero => simp only [total]; grind
  | succ n ih =>
    simp only [total]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    grind

variable {n : Nat} (s : CyclicRoot F (n+1))

/-- Sum over all nonprincipal characters. The constant term removed is the
uniform probability, since the character of frequency zero is one. -/
theorem centered (x y z c : Fin (n+1)) :
    (if x+y+z = c then (1:F) else 0) - ((n+1:Nat) : F)⁻¹ =
      total n (fun u => (s.character u.succ c)⁻¹ *
        (((n+1:Nat) : F)⁻¹ * s.character u.succ x * s.character u.succ y *
          s.character u.succ z)) := by
  have hz (d : Fin (n+1)) : s.character 0 d = 1 := by
    rw [character, Fin.val_zero, Nat.zero_mul, Semiring.pow_zero]
  have he := s.at_target c (x+y+z)
  simp only [eq_comm (a := c) (b := x+y+z)] at he
  rw [total, hz, hz, Field.inv_one, Semiring.mul_one, Semiring.one_mul] at he
  rw [← he]
  have cancel (a b : F) : a + b - a = b := by grind
  rw [cancel]
  apply congrArg (total n)
  funext u
  simp only [s.character_add, Semiring.mul_assoc]

/-- Evaluation on all nonzero residues, with a row for each nonprincipal
character. This basis works with the same evaluation list in all three legs. -/
def basis (u x : Fin n) := s.character u.succ x.succ

def dual (u x : Fin n) : F := ((n+1:Nat) : F)⁻¹ * ((s.basis u x)⁻¹ - 1)

theorem basis_dual (u v : Fin n) :
    total n (fun x => s.basis u x * s.dual v x) = if u = v then 1 else 0 := by
  have hu := s.at_frequency u.succ v.succ
  have hv := s.at_frequency u.succ 0
  have hz (x : Fin (n+1)) : s.character 0 x = 1 := by
    rw [character, Fin.val_zero, Nat.zero_mul, Semiring.pow_zero]
  have h' (x : Fin (n+1)) : s.character x 0 = 1 :=
    (s.character_symm x 0).trans (hz x)
  simp only [Fin.succ_inj, h', total, Field.inv_one, Semiring.mul_one] at hu
  simp only [Fin.succ_ne_zero, if_false, hz, total, h', Field.inv_one, Semiring.mul_one] at hv
  let a : F := ((n+1:Nat) : F)⁻¹
  let p := fun x => a * s.basis u x
  let q := fun x => p x * (s.basis v x)⁻¹
  have h (x : Fin n) : s.basis u x * s.dual v x = q x - p x := by
    dsimp only [dual, p, q, a]
    grind
  have h₁ : a + total n q = (if u = v then 1 else 0) := hu
  have h₂ : a + total n p = 0 := hv
  simp only [h, sum_sub]
  grind

theorem dual_basis (x y : Fin n) :
    total n (fun u => s.dual u x * s.basis u y) = if x = y then 1 else 0 := by
  have he := s.basis_dual y x
  simp only [eq_comm (a := y) (b := x)] at he
  refine Eq.trans ?_ he
  apply congrArg (total n)
  funext u
  unfold dual basis
  rw [s.character_symm u.succ x.succ, s.character_symm u.succ y.succ,
    CommSemiring.mul_comm]

#print axioms character_add
#print axioms centered
#print axioms basis_dual
#print axioms dual_basis

/-! ## Fixed maps on the original residue arrays -/

private theorem sum_add (f g : Fin m → F) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => simp only [total, AddCommMonoid.add_zero]
  | succ n ih =>
    simp only [total]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    grind

private theorem transpose_sum (f : Fin m → Fin n → F) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => simp only [total, sum_const, Semiring.mul_zero]
  | succ m ih =>
    simp only [total]
    rw [ih (fun i j => f i.succ j), sum_add]

private theorem at_index (i : Fin m) (f : Fin m → F) :
    total m (fun j => if i = j then f j else 0) = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [total, if_true, Ne.symm (Fin.succ_ne_zero _), if_false,
        sum_const, Semiring.mul_zero, AddCommMonoid.add_zero]
    | succ i =>
      simp only [total, Fin.succ_ne_zero, if_false, Fin.succ_inj, AddCommMonoid.zero_add]
      exact ih i (fun j => f j.succ)

/-- One row of a linear map applied to the character columns. -/
def row (a : Fin n → F) (u : Fin n) := total n (fun x => a x * s.basis u x)

/-- Every prescribed row on the nonprincipal characters is attained
by a row of a linear map on the nonzero residues. -/
theorem row_inverse (a : Fin n → F) (u : Fin n) :
    s.row (fun x => total n (fun v => a v * s.dual v x)) u = a u := by
  unfold row
  have he (x : Fin n) :
      total n (fun v => a v * s.dual v x) * s.basis u x =
        total n (fun v => a v * (s.basis u x * s.dual v x)) := by
    rw [CommSemiring.mul_comm, mul_sum]
    apply congrArg (total n)
    funext v
    grind
  simp only [he]
  rw [transpose_sum (fun x v => a v * (s.basis u x * s.dual v x))]
  simp only [← mul_sum, s.basis_dual]
  refine Eq.trans ?_ (at_index u a)
  apply congrArg (total n)
  funext v
  split <;> simp only [Semiring.mul_one, Semiring.mul_zero]

private theorem distribute (a : Fin n → F) (f : Fin n → F) :
    total n (fun x => a x * total n (fun u => f u * s.basis u x)) =
      total n (fun u => f u * s.row a u) := by
  simp only [mul_sum, row]
  rw [transpose_sum (fun x u => a x * (f u * s.basis u x))]
  apply congrArg (total n)
  funext u
  apply congrArg (total n)
  funext x
  grind

def groupTensor (c : Fin (n+1)) : Tensor F (Fin n) (Fin n) (Fin n) :=
  fun x y z => (if x.succ + y.succ + z.succ = c then 1 else 0) - ((n+1:Nat) : F)⁻¹

theorem apply_rows (a b d : Fin n → F) (c : Fin (n+1)) :
    total n (fun x => a x * total n (fun y => b y *
      total n (fun z => d z * groupTensor c x y z))) =
    total n (fun u => (s.character u.succ c)⁻¹ *
      (((n+1:Nat) : F)⁻¹ * s.row a u * s.row b u * s.row d u)) := by
  let e := fun u : Fin n => (s.character u.succ c)⁻¹ * ((n+1:Nat) : F)⁻¹
  have hc (x y z : Fin n) : groupTensor c x y z =
      total n (fun u => e u * s.basis u x * s.basis u y * s.basis u z) := by
    unfold groupTensor
    rw [s.centered]
    simp only [e, basis, Semiring.mul_assoc]
  have hd (x y : Fin n) : total n (fun z => d z * groupTensor c x y z) =
      total n (fun u => e u * s.row d u * s.basis u x * s.basis u y) := by
    simp only [hc]
    rw [s.distribute d (fun u => e u * s.basis u x * s.basis u y)]
    apply congrArg (total n)
    funext u
    grind
  have hb (x : Fin n) : total n (fun y => b y *
      total n (fun z => d z * groupTensor c x y z)) =
      total n (fun u => e u * s.row d u * s.row b u * s.basis u x) := by
    simp only [hd]
    rw [s.distribute b (fun u => e u * s.row d u * s.basis u x)]
    apply congrArg (total n)
    funext u
    grind
  simp only [hb]
  rw [s.distribute a (fun u => e u * s.row d u * s.row b u)]
  apply congrArg (total n)
  funext u
  dsimp only [e]
  grind

variable {X Y Z : Type}

/-- The three matrices act on the original residue indices, independently
of the target. Every nonzero residue is used once on each axis. -/
def FromCentered (W : Fin (n+1) → Tensor F X Y Z) : Prop :=
  ∃ (A : X → Fin n → F) (B : Y → Fin n → F) (C : Z → Fin n → F),
    ∀ c i j k, W c i j k = total n (fun x => A i x * total n (fun y => B j y *
      total n (fun z => C k z * groupTensor c x y z)))

private def slots (u : Fin (n+1)) : Nat := if u = 0 then 0 else 1

private theorem convert (W : Fin (n+1) → Tensor F X Y Z) :
    FromCentered W ↔ Restricts s.transform slots (fun _ _ => ((n+1:Nat) : F)⁻¹) W := by
  let rowAt := fun {I : Type} (P : (u : Fin (n+1)) → Fin (slots u) → I → F) (u : Fin n) =>
    P u.succ ⟨0,by simp [slots, Fin.succ_ne_zero]⟩
  have h (c : Fin (n+1)) (i : X) (j : Y) (k : Z)
      (P : (u : Fin (n+1)) → Fin (slots u) → X → F)
      (Q : (u : Fin (n+1)) → Fin (slots u) → Y → F)
      (R : (u : Fin (n+1)) → Fin (slots u) → Z → F) :
      total (n+1) (fun u => s.transform.synthesis c u * total (slots u) (fun l =>
       ((n+1:Nat) : F)⁻¹ * P u l i * Q u l j * R u l k)) =
      total n (fun u => (s.character u.succ c)⁻¹ *
       (((n+1:Nat) : F)⁻¹ * rowAt P u i * rowAt Q u j * rowAt R u k)) := by
    have hz (f : Fin (slots (0 : Fin (n+1))) → F) :
        total (slots (0 : Fin (n+1))) f = 0 := rfl
    have single {k : Nat} (hk : k = 1) (f : Fin k → F) :
        total k f = f ⟨0,by omega⟩ := by
      subst k
      rw [total, total, AddCommMonoid.add_zero]
      rfl
    have ho (u : Fin n) (f : Fin (slots u.succ) → F) :
        total (slots u.succ) f = f ⟨0,by simp [slots, Fin.succ_ne_zero]⟩ :=
      single (by simp [slots, Fin.succ_ne_zero]) f
    rw [total, hz, Semiring.mul_zero, AddCommMonoid.zero_add]
    simp only [ho]
    rfl
  constructor
  · rintro ⟨A,B,C,hW⟩
    let columns := fun {I : Type} (A : I → Fin n → F) (u : Fin (n+1)) (_ : Fin (slots u))
        (i : I) => Fin.cases (motive := fun _ => F) (0:F) (s.row (A i)) u
    refine ⟨columns A, columns B, columns C, ?_⟩
    intro c i j k
    rw [hW, s.apply_rows, h]
    simp only [rowAt, columns, Fin.cases_succ]
  · rintro ⟨P,Q,R,hW⟩
    let matrix := fun {I : Type} (P : (u : Fin (n+1)) → Fin (slots u) → I → F)
        (i : I) (x : Fin n) => total n (fun v => rowAt P v i * s.dual v x)
    refine ⟨matrix P, matrix Q, matrix R, ?_⟩
    intro c i j k
    rw [hW, h, s.apply_rows]
    simp only [matrix, s.row_inverse]

/-- A full rank test for the single cyclic group, in the residue basis.
It includes the vanishing mean at the principal frequency. -/
theorem restriction_iff (W : Fin (n+1) → Tensor F X Y Z) :
    FromCentered W ↔
      ∀ u, RankLE (if u = 0 then 0 else 1) (coefficient s.transform W u) := by
  rw [s.convert W]
  exact fixed_restriction_iff _ _ _ (fun _ _ h => s.size (Field.inv_eq_zero_iff.mp h)) _

#print axioms row_inverse
#print axioms apply_rows
#print axioms restriction_iff

include s in
/-- No nonempty diagonal concentrated at one target can be recovered
from a single copy, since the frequency at zero has no slot. -/
theorem one_copy (c₀ : Fin (n+1)) (t : Nat) :
    FromCentered (fun c => diagonal (if c₀ = c then (1:F) else 0) t) ↔ t = 0 := by
  rw [s.convert, s.indicator_iff _ _ (fun _ _ h => s.size (Field.inv_eq_zero_iff.mp h))]
  constructor
  · intro ht
    simpa [slots] using ht 0
  · rintro rfl u
    exact Nat.zero_le _

#print axioms one_copy

end CyclicRoot
end TensorFrequency
