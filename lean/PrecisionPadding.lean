import PowerSamples

/-!
# Rounding a common bound on multiplicities

An exponent may occur in several pairs of a list. We first add all
multiplicities at the same exponent, then round down the scaled bound
at each exponent. The result contains every admissible list and can
be padded to the prescribed size.
-/

namespace PrecisionPadding
open PowerMoments

abbrev Data := List (Nat × Nat)

def weight : Data → Nat → Nat
  | [], _ => 0
  | (r,b) :: xs, j => (if r = j then b else 0) + weight xs j

def supported (xs : Data) (k : Nat) : Prop := ∀ x ∈ xs, x.1 < k

@[simp] theorem weight_zero (xs : Data) : weight xs 0 = ones xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨r,b⟩; rw [weight, ones, ih]

@[simp] theorem weight_append (xs ys : Data) (j : Nat) :
    weight (xs ++ ys) j = weight xs j + weight ys j := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => rcases x with ⟨r,b⟩; simp [weight, ih, Nat.add_assoc]

@[simp] theorem weight_copies (a : Nat) (xs : Data) (j : Nat) :
    weight (copies a xs) j = a * weight xs j := by
  induction xs with
  | nil => simp [copies, weight]
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    unfold copies at *
    rw [List.map_cons, weight, ih, weight, Nat.mul_add]
    split <;> simp

@[simp] theorem weight_double_zero (xs : Data) : weight (double xs) 0 = 0 := by
  rw [weight_zero, ones_double]

@[simp] theorem weight_double_succ (xs : Data) (j : Nat) :
    weight (double xs) (j+1) = weight xs j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    unfold double at *
    rw [List.map_cons, weight, ih, weight]
    simp

theorem supported_append {xs ys : Data} {k : Nat} (hx : supported xs k)
    (hy : supported ys k) : supported (xs ++ ys) k := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

theorem supported_copies {xs : Data} {k : Nat} (a : Nat) (hx : supported xs k) :
    supported (copies a xs) k := by
  intro x h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact hx y hy

theorem supported_double {xs : Data} {k : Nat} (hx : supported xs k) :
    supported (double xs) (k+1) := by
  intro x h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact Nat.succ_lt_succ (hx y hy)

theorem supported_mono {xs : Data} {k l : Nat} (hx : supported xs k) (h : k ≤ l) :
    supported xs l := fun x hmem => Nat.lt_of_lt_of_le (hx x hmem) h

private def pack : Nat → (Nat → Nat) → Data
  | 0, _ => []
  | k+1, f => (k,f k) :: pack k f

private theorem pack_congr (k : Nat) (f g : Nat → Nat) (he : ∀ j, j < k → f j = g j) :
    pack k f = pack k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pack, pack, he k (by omega), ih (fun j hj => he j (by omega))]

private theorem pack_ones (k : Nat) (f : Nat → Nat) (hz : f 0 = 0) :
    ones (pack k f) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pack, ones, ih]
    split
    · next h => rw [h,hz]
    · rfl

private theorem extra (k r b i : Nat) (f : Nat → Nat) (hr : r < k) :
    moment (pack k (fun j => (if r = j then b else 0) + f j)) i =
      b*(2^r)^i + moment (pack k f) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pack, pack, moment, moment]
    by_cases he : r = k
    · subst r
      rw [if_pos rfl, Nat.add_mul, Nat.add_assoc, pack_congr k _ f (by
        intro j hj
        rw [if_neg (show k ≠ j by omega), Nat.zero_add])]
    · rw [if_neg he, Nat.zero_add, ih (by omega)]
      omega

private theorem as_weights (xs : Data) (k i : Nat) (hs : supported xs k) :
    moment (pack k (weight xs)) i = moment xs i := by
  induction xs with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [pack, moment, weight, Nat.zero_mul, Nat.zero_add] using ih (by simp [supported])
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    have hr : r < k := hs (r,b) (by simp)
    have ht : supported xs k := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    rw [moment, ← ih ht]
    exact extra k r b i (weight xs) hr

private theorem pack_size (k d n : Nat) (f g : Nat → Nat)
    (he : ∀ j, f j * d ≤ g j * n) :
    moment (pack k f) 0 * d ≤ moment (pack k g) 0 * n := by
  induction k with
  | zero => simp [pack, moment]
  | succ k ih =>
    simp only [pack, moment, Nat.pow_zero, Nat.mul_one, Nat.add_mul]
    exact Nat.add_le_add (he k) ih

private theorem pack_split (k i : Nat) (f g : Nat → Nat) (he : ∀ j, g j ≤ f j) :
    moment (pack k f) i =
      moment (pack k g) i + moment (pack k (fun j => f j - g j)) i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm := Nat.mul_le_mul_right ((2^k)^i) (he k)
    simp only [pack, moment, Nat.sub_mul]
    omega

/-- A common integer multiset for all lists satisfying a scaled bound
at each exponent. Only the unused multiplicities depend on the list. -/
theorem pad (B : Data) (d n k t N : Nat) (hd : 0 < d) (h0 : ones B = 0)
    (hs : supported B k) (hm : moment B 0 ≤ 12*d) (hn : t+12*n ≤ N) :
    ∃ F : Data, moment F 0 = N ∧ ones F = t ∧
      ∀ xs : Data, supported xs k → ones xs = 0 →
        (∀ j, weight xs j * d ≤ weight B j * n) →
        ∃ pad : Data, ones pad = t ∧ ∀ i, moment F i = moment xs i + moment pad i := by
  let f := fun j => weight B j * n / d
  have hf : f 0 = 0 := by simp [f,h0]
  have hl : moment (pack k f) 0 ≤ 12*n := by
    apply Nat.le_of_mul_le_mul_right _ hd
    have hh := pack_size k d n f (weight B) (fun j => Nat.div_mul_le_self _ _)
    rw [as_weights B k 0 hs] at hh
    apply Nat.le_trans hh
    rw [Nat.mul_right_comm 12 n d]
    exact Nat.mul_le_mul_right n hm
  let u := N - t - moment (pack k f) 0
  refine ⟨(0,t)::(1,u)::pack k f, ?_, ?_, ?_⟩
  · simp only [moment, Nat.pow_zero, Nat.mul_one]
    unfold u
    omega
  · simp [ones, pack_ones k f hf]
  intro xs hx _ hb
  have he (j : Nat) : weight xs j ≤ f j := (Nat.le_div_iff_mul_le hd).mpr (hb j)
  let g := fun j => f j - weight xs j
  have hg : g 0 = 0 := by simp [g,hf]
  refine ⟨(0,t)::(1,u)::pack k g, ?_, ?_⟩
  · simp [ones, pack_ones k g hg]
  intro i
  have hi := pack_split k i f (weight xs) he
  rw [as_weights xs k i hx] at hi
  simp only [moment, hi]
  unfold g
  omega

#print axioms pad

end PrecisionPadding
