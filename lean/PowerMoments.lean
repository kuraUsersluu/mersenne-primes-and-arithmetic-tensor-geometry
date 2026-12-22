import PrimeArithmetic

/-!
Power sums on a multiset of powers of two.
Each pair (r,b) represents b copies of 2^r. This lets us state the examples
with more than two hundred million entries without expanding their lists.
The zero-th moment is the cardinality, counting multiplicities.
-/
namespace PowerMoments

def triangle : Nat → Nat
  | 0 => 0
  | m+1 => m+1 + triangle m

theorem twice_triangle (m : Nat) : 2 * triangle m = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [triangle]; grind

/-- Shifts in the factors X+c, in order. -/
def shifts : Nat → List Nat
  | 0 => []
  | m+1 => 2*(2^triangle m - 1) :: (shifts m).map (2*·)

def value : List Nat → Nat → Nat
  | [], _ => 1
  | c :: cs, x => (x+c) * value cs x

@[simp] theorem shifts_length (m : Nat) : (shifts m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shifts, ih]

private theorem scale (cs : List Nat) (x : Nat) :
    value (cs.map (2*·)) (2*x) = 2^cs.length * value cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, value, ih, value, List.length_cons, Nat.pow_succ, ← Nat.mul_add]
    ac_rfl

theorem recurrence (m x : Nat) :
    value (shifts (m+1)) (2*x) =
      2^(m+1) * ((x+(2^triangle m-1)) * value (shifts m) x) := by
  rw [shifts, value, scale, shifts_length, ← Nat.mul_add, Nat.pow_succ]
  ac_rfl

private theorem odd_shifts (cs : List Nat) : value (cs.map (2*·)) 1 % 2 = 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, value, Nat.mul_mod, ih]
    have : (1 + 2*c) % 2 = 1 := by omega
    rw [this]

theorem odd (m : Nat) : value (shifts m) 1 % 2 = 1 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [shifts, value, Nat.mul_mod, odd_shifts]
    have : (1 + 2*(2^triangle m-1)) % 2 = 1 := by omega
    rw [this]

theorem vanishes (m r : Nat) : 2^triangle m ∣ value (shifts m) (2^(r+1)) := by
  induction m generalizing r with
  | zero => exact Nat.one_dvd _
  | succ m ih =>
    rw [show (2:Nat)^(r+1) = 2*2^r from Nat.pow_succ', recurrence, triangle, Nat.pow_add]
    apply Nat.mul_dvd_mul (Nat.dvd_refl _)
    cases r with
    | zero =>
      rw [Nat.pow_zero, Nat.add_sub_of_le (Nat.two_pow_pos _)]
      exact Nat.dvd_mul_right _ _
    | succ r => exact Nat.dvd_mul_left_of_dvd (ih r) _

def moment : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (r,b) :: xs, k => b * (2^r)^k + moment xs k

def ones : List (Nat × Nat) → Nat
  | [] => 0
  | (r,b) :: xs => (if r = 0 then b else 0) + ones xs

/-- On input the power sums C_i, compute the sum of u^k times the
product of the factors u+c. No individual entry u is used here. -/
def combine : List Nat → (Nat → Nat) → Nat → Nat
  | [], C, k => C k
  | c :: cs, C, k => combine cs C (k+1) + c * combine cs C k

theorem combine_mod {C D : Nat → Nat} {t k : Nat} (cs : List Nat)
    (h : ∀ i, i ≤ k + cs.length → C i % t = D i % t) :
    combine cs C k % t = combine cs D k % t := by
  induction cs generalizing k with
  | nil => exact h k (by simp)
  | cons c cs ih =>
    rw [List.length_cons] at h
    rw [combine, combine, Nat.add_mod, Nat.add_mod _ (_ * combine cs D _),
      ih (k:=k+1) (fun i hi => h i (by omega)), Nat.mul_mod,
      ih (k:=k) (fun i hi => h i (by omega)), ← Nat.mul_mod]

private theorem combine_nil (cs : List Nat) (k : Nat) :
    combine cs (moment []) k = 0 := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp only [combine, ih, Nat.mul_zero, Nat.zero_add]

theorem combine_cons (cs : List Nat) (k r b : Nat) (xs : List (Nat × Nat)) :
    combine cs (moment ((r,b) :: xs)) k =
      b * (2^r)^k * value cs (2^r) + combine cs (moment xs) k := by
  induction cs generalizing k with
  | nil => simp [combine, moment, value]
  | cons c cs ih =>
    rw [combine, ih, ih, combine, value, Nat.pow_succ (2^r) k]
    grind

theorem congruence (m : Nat) (xs : List (Nat × Nat)) :
    combine (shifts m) (moment xs) 0 % 2^triangle m =
      (ones xs * value (shifts m) 1) % 2^triangle m := by
  induction xs with
  | nil => rw [combine_nil, ones, Nat.zero_mul]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    rw [combine_cons, Nat.pow_zero, Nat.mul_one, ones, Nat.add_mul,
      Nat.add_mod, ih, ← Nat.add_mod]
    cases r with
    | zero => rfl
    | succ r =>
      rw [if_neg (Nat.succ_ne_zero _), Nat.zero_mul, Nat.zero_add]
      have hd := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (vanishes m r) b)
      rw [Nat.add_mod, hd, Nat.zero_add, Nat.mod_mod]

theorem recover_mod (m t : Nat) (xs : List (Nat × Nat)) :
    combine (shifts m) (moment xs) 0 % 2^triangle m =
        (t * value (shifts m) 1) % 2^triangle m ↔
    ones xs % 2^triangle m = t % 2^triangle m := by
  rw [congruence]
  have h2 : Nat.Coprime 2 (value (shifts m) 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd, Nat.gcd_one_left]
  constructor
  · exact PrimeArithmetic.cancelMod (h2.pow_left _)
  · intro h
    rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem ones_le (xs : List (Nat × Nat)) : ones xs ≤ moment xs 0 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rcases x with ⟨r,b⟩; simp [ones,moment]; split <;> omega

theorem recover (m t : Nat) (xs : List (Nat × Nat))
    (h : moment xs 0 < 2^triangle m) (ht : t < 2^triangle m) :
    ones xs = t ↔ combine (shifts m) (moment xs) 0 % 2^triangle m =
      (t * value (shifts m) 1) % 2^triangle m := by
  rw [recover_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ones_le _) h), Nat.mod_eq_of_lt ht]

theorem equal_residues (m : Nat) (xs ys : List (Nat × Nat))
    (h : ∀ i, i ≤ m → moment xs i % 2^triangle m = moment ys i % 2^triangle m) :
    ones xs % 2^triangle m = ones ys % 2^triangle m := by
  apply (recover_mod m (ones ys) xs).mp
  rw [← congruence]
  apply combine_mod
  simpa using h

/-! Equal power sums through order m and a difference of precisely
2^triangle m ones. The construction uses two operations on multisets. -/

def copies (a : Nat) (xs : List (Nat × Nat)) := xs.map (fun x => (x.1,a*x.2))
def double (xs : List (Nat × Nat)) := xs.map (fun x => (x.1+1,x.2))

@[simp] theorem moment_append (xs ys : List (Nat × Nat)) (k : Nat) :
    moment (xs ++ ys) k = moment xs k + moment ys k := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih => rcases x with ⟨r,b⟩; simp [moment, ih, Nat.add_assoc]

@[simp] theorem ones_append (xs ys : List (Nat × Nat)) :
    ones (xs ++ ys) = ones xs + ones ys := by
  induction xs with
  | nil => simp [ones]
  | cons x xs ih => rcases x with ⟨r,b⟩; simp [ones, ih, Nat.add_assoc]

@[simp] theorem moment_copies (a : Nat) (xs : List (Nat × Nat)) (k : Nat) :
    moment (copies a xs) k = a * moment xs k := by
  induction xs with
  | nil => simp [copies, moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    unfold copies at *
    rw [List.map_cons, moment, ih, moment, Nat.mul_add, Nat.mul_assoc]

@[simp] theorem moment_double (xs : List (Nat × Nat)) (k : Nat) :
    moment (double xs) k = 2^k * moment xs k := by
  induction xs with
  | nil => simp [double, moment]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    unfold double at *
    rw [List.map_cons, moment, ih, moment, Nat.mul_add]
    change b * (2^(r+1))^k + _ = _ + _
    rw [Nat.pow_succ, Nat.mul_pow]
    ac_rfl

@[simp] theorem ones_copies (a : Nat) (xs : List (Nat × Nat)) :
    ones (copies a xs) = a * ones xs := by
  induction xs with
  | nil => simp [copies, ones]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    unfold copies at *
    rw [List.map_cons, ones, ih, ones, Nat.mul_add]
    split <;> simp_all

@[simp] theorem ones_double (xs : List (Nat × Nat)) :
    ones (double xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    unfold double at *
    rw [List.map_cons, ones, ih]
    simp

def examplePair : Nat → List (Nat × Nat) × List (Nat × Nat)
  | 0 => ([(0,1)], [(1,1)])
  | m+1 =>
    let z := examplePair m
    (copies (2^(m+1)) z.1 ++ double z.2, copies (2^(m+1)) z.2 ++ double z.1)

theorem example_moments (m i : Nat) (hi : i ≤ m) :
    moment (examplePair m).1 i = moment (examplePair m).2 i := by
  induction m with
  | zero => rw [show i = 0 by omega]; rfl
  | succ m ih =>
    simp only [examplePair, moment_append, moment_copies, moment_double]
    by_cases h : i ≤ m
    · rw [ih h]
    · rw [show i = m+1 by omega, Nat.add_comm]

theorem example_ones (m : Nat) :
    ones (examplePair m).1 = 2^triangle m ∧ ones (examplePair m).2 = 0 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih => simp [examplePair, ih.1, ih.2, triangle, Nat.pow_add]

/-- Any modulus recoverable uniformly from exact moments divides 2^triangle m. -/
theorem maximal_modulus (m d : Nat)
    (h : ∀ xs ys : List (Nat × Nat), (∀ i, i ≤ m → moment xs i = moment ys i) →
          ones xs % d = ones ys % d) : d ∣ 2^triangle m := by
  have he := h _ _ (example_moments m)
  rw [(example_ones m).1, (example_ones m).2, Nat.zero_mod] at he
  exact Nat.dvd_iff_mod_eq_zero.mpr he

def exampleSize : Nat → Nat
  | 0 => 1
  | m+1 => (2^(m+1)+1) * exampleSize m

theorem example_size (m : Nat) : moment (examplePair m).1 0 = exampleSize m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [examplePair, moment_append, moment_copies, moment_double, exampleSize]
    rw [← example_moments m 0 (Nat.zero_le m), ih, Nat.add_mul, Nat.pow_zero]

theorem padded_pair (m a b : Nat) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = a + b + exampleSize m ∧
      moment ys 0 = a + b + exampleSize m ∧
      (∀ i, i ≤ m → moment xs i = moment ys i) ∧
      ones xs = a ∧ ones ys = a + 2^triangle m := by
  let extra : List (Nat × Nat) := [(0,a),(1,b)]
  have he : moment extra 0 = a+b := by simp [extra, moment]
  have ho : ones extra = a := by simp [extra, ones]
  refine ⟨extra ++ (examplePair m).2, extra ++ (examplePair m).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [moment_append, he, ← example_moments m 0 (Nat.zero_le m), example_size]
  · rw [moment_append, he, example_size]
  · intro i hi
    rw [moment_append, moment_append, example_moments m i hi]
  · rw [ones_append, ho, (example_ones m).2, Nat.add_zero]
  · rw [ones_append, ho, (example_ones m).1]

/-- The six-moment example padded to the number of primes in the interval
of index 4. The prime count itself is external to this theorem. -/
theorem six_insufficient :
    ∃ xs ys : List (Nat × Nat), moment xs 0 = 203273679 ∧ moment ys 0 = 203273679 ∧
      (∀ i, i ≤ 6 → moment xs i = moment ys i) ∧ ones xs = 31 ∧ ones ys = 2097183 :=
  padded_pair 6 31 198350873

theorem seven_numbers :
    shifts 7 = [4194302,131068,8184,1008,224,64,0] ∧ 2^triangle 7 = 268435456 ∧
    value (shifts 7) 1 % 2^triangle 7 = 31184795 ∧
    (31 * value (shifts 7) 1) % 2^triangle 7 = 161422277 := by decide +kernel

theorem seven (xs : List (Nat × Nat)) (h : moment xs 0 < 2^28) :
    ones xs = 31 ↔ combine (shifts 7) (moment xs) 0 % 2^28 = 161422277 := by
  have hh := recover 7 31 xs h (by decide)
  rw [seven_numbers.2.2.2] at hh
  exact hh

#print axioms twice_triangle
#print axioms recurrence
#print axioms odd
#print axioms vanishes
#print axioms combine_mod
#print axioms combine_cons
#print axioms congruence
#print axioms recover_mod
#print axioms recover
#print axioms equal_residues
#print axioms example_moments
#print axioms example_ones
#print axioms maximal_modulus
#print axioms example_size
#print axioms six_insufficient
#print axioms seven_numbers
#print axioms seven

end PowerMoments
