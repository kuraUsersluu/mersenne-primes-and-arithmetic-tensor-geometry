import FourRoots
import PowerMoments

/-!
# Four fixed power sums below the critical size

An entry (r,b) represents b copies of the value 2^r. The polynomial
records all multiplicities, even if an exponent occurs several times.
-/

open Polynomial PowerMoments FourRoots
namespace FourFixed
abbrev Data := List (ℕ × ℕ)

noncomputable def record : Data → ℤ[X]
  | [] => 0
  | (r,b) :: xs => C (b:ℤ)*X^r + record xs

theorem sample (xs : Data) (i : ℕ) :
    (record xs).eval (2^i) = (moment xs i : ℤ) := by
  induction xs with
  | nil => simp [record,moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [record, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_right_comm, ih, moment]
    push_cast
    rfl

theorem sample_zero (xs : Data) : (record xs).eval 0 = (ones xs : ℤ) := by
  induction xs with
  | nil => simp [record,ones]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    by_cases h : r = 0
    · simp [record,ones,h,ih]
    · simp [record,ones,h,ih,zero_pow h]

theorem step (r b : ℕ) (xs : Data) (j : ℤ) (hj : 0 < j) :
    atIndex (record ((r,b)::xs)) j = (if j = r then (b:ℤ) else 0) + atIndex (record xs) j := by
  have he : j.toNat = r ↔ j = r := by omega
  simp only [atIndex, if_neg (not_lt.mpr hj.le), record, coeff_add, coeff_C_mul_X_pow, he]

theorem mass (xs : Data) (j : ℤ) (hj : 0 < j) :
    0 ≤ atIndex (record xs) j ∧
    atIndex (record xs) j + (ones xs:ℤ) ≤ moment xs 0 := by
  induction xs with
  | nil => simp [atIndex,record,ones,moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [step _ _ _ _ hj,ones,moment,pow_zero,mul_one]
    split_ifs <;> omega

theorem two_terms (xs : Data) (j k : ℤ) (hj : 0 < j) (hk : 0 < k) (hne : j ≠ k) :
    atIndex (record xs) j + atIndex (record xs) k + (ones xs:ℤ) ≤ moment xs 0 := by
  induction xs with
  | nil => simp [atIndex,record,ones,moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [step _ _ _ _ hj,step _ _ _ _ hk,ones,moment,pow_zero,mul_one]
    split_ifs <;> omega

structure Agree (xs ys : Data) : Prop where
  size : moment xs 0 = moment ys 0
  residue : ones xs % 36 = ones ys % 36
  four : moment xs 4 = moment ys 4
  five : moment xs 5 = moment ys 5
  six : moment xs 6 = moment ys 6
  seven : moment xs 7 = moment ys 7

theorem Agree.symm {xs ys : Data} (h : Agree xs ys) : Agree ys xs :=
  ⟨h.size.symm,h.residue.symm,h.four.symm,h.five.symm,h.six.symm,h.seven.symm⟩

theorem gap {xs ys : Data} (h : Agree xs ys) (ho : ones xs < ones ys) :
    ones xs + 37748736 ≤ ones ys ∧ ones xs + 38094968 ≤ moment xs 0 := by
  let f := record ys - record xs
  have e0 : f.eval 0 = (ones ys:ℤ) - ones xs := by rw [eval_sub,sample_zero,sample_zero]
  have hp : 0 < f.eval 0 := by omega
  have hd : (36:ℤ) ∣ f.eval 0 := by have := h.residue; omega
  have e1 : f.eval 1 = 0 := by
    have hh : f.eval (2^0) = 0 := by rw [eval_sub,sample,sample,h.size,sub_self]
    simpa using hh
  have e4 : f.eval 16 = 0 := by
    change f.eval (2^4) = 0
    rw [eval_sub,sample,sample,h.four,sub_self]
  have e5 : f.eval 32 = 0 := by
    change f.eval (2^5) = 0
    rw [eval_sub,sample,sample,h.five,sub_self]
  have e6 : f.eval 64 = 0 := by
    change f.eval (2^6) = 0
    rw [eval_sub,sample,sample,h.six,sub_self]
  have e7 : f.eval 128 = 0 := by
    change f.eval (2^7) = 0
    rw [eval_sub,sample,sample,h.seven,sub_self]
  have hm := multiple hp hd e4 e5 e6 e7
  refine ⟨by omega, ?_⟩
  by_contra hn
  have he := h.size
  have hg := mass ys 1 (by decide)
  apply large hp hd e1 e4 e5 e6 e7 (by omega)
  · intro j hj
    have h1 := mass xs j hj
    have h2 := mass ys j hj
    rw [at_sub]
    omega
  · intro j k hj hk hne
    have h1 := (mass xs j hj).1
    have h2 := (mass xs k hk).1
    have h3 := two_terms ys j k hj hk hne
    rw [at_sub, at_sub]
    omega

#print axioms sample
#print axioms sample_zero
#print axioms mass
#print axioms two_terms
#print axioms gap
end FourFixed
