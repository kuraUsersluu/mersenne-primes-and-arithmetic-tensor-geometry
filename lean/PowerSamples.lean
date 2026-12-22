import PowerMoments

/-!
Recovery from arbitrary sets of power sums with independently specified
precisions, in any integral base q ≥ 2. A missing order is represented
by zero digits. Exact orders can be given h digits for target precision h.
The negative direction constructs equal-size multisets which agree
exactly at every order with at least h digits. The final theorems give
the largest recoverable modulus for arbitrary sets of exact orders.
-/
namespace PowerSamples

/-- Inspect the largest remaining order. If its precision reaches the
current target, subtract the order from the target, and subtract i digits
from each lower order i. Otherwise discard this order. -/
def enough : Nat → (Nat → Nat) → Nat → Prop
  | 0, _, h => h = 0
  | m+1, b, h =>
    if h ≤ b (m+1) then enough m (fun i => b i-i) (h-(m+1))
    else enough m b h

theorem enough_zero (m : Nat) (b : Nat → Nat) : enough m b 0 := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => rw [enough, if_pos (Nat.zero_le _), Nat.zero_sub]; apply ih

/-- Integer polynomials, viewed as functions on integers. -/
inductive Polynomial : (Int → Int) → Prop where
  | const (a : Int) : Polynomial (fun _ => a)
  | id : Polynomial (fun x => x)
  | add {f g} (hf : Polynomial f) (hg : Polynomial g) :
      Polynomial (fun x => f x + g x)
  | mul {f g} (hf : Polynomial f) (hg : Polynomial g) :
      Polynomial (fun x => f x * g x)

private theorem divide {f : Int → Int} (hf : Polynomial f) (y : Int) :
    ∃ g : Int → Int, Polynomial g ∧ ∀ x : Int, f x = f y + (y-x)*g x := by
  induction hf with
  | const c => exact ⟨_, Polynomial.const 0, by intro x; simp⟩
  | id => exact ⟨_, Polynomial.const (-1), by intro x; grind⟩
  | @add f g hf hg ihf ihg =>
    obtain ⟨F,hF,eF⟩ := ihf
    obtain ⟨G,hG,eG⟩ := ihg
    refine ⟨_, hF.add hG, ?_⟩
    intro x
    have := eF x
    have := eG x
    grind
  | @mul f g hf hg ihf ihg =>
    obtain ⟨F,hF,eF⟩ := ihf
    obtain ⟨G,hG,eG⟩ := ihg
    refine ⟨_, (hF.mul hg).add ((Polynomial.const (f y)).mul hG), ?_⟩
    intro x
    have := eF x
    have := eG x
    grind

private theorem divides_pow (q : Nat) {i j : Nat} (h : i ≤ j) :
    (q:Int)^i ∣ (q:Int)^j := by
  simpa only [Int.natCast_pow] using Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q h)

private theorem cancel_pow {q : Nat} (hq : 2 ≤ q) {k : Nat} (hk : 0 < k)
    (d : Nat) (x : Int) (hd : (q:Int)^d ∣ ((q:Int)^k - 1)*x) : (q:Int)^d ∣ x := by
  have hpos : 0 < q^k := Nat.pow_pos (by omega)
  have hdiv : q ∣ q^k := by simpa using Nat.pow_dvd_pow q hk
  have hc : q.Coprime (q^k-1) := by
    apply Nat.gcd_eq_one_iff.mpr
    intro c h1 h2
    have h := Nat.dvd_sub (Nat.dvd_trans h1 hdiv) h2
    rw [show q^k-(q^k-1)=1 by omega] at h
    exact Nat.dvd_one.mp h
  have ha : (q:Int)^k - 1 = ((q^k-1:Nat):Int) := by
    rw [Int.natCast_sub hpos, Int.natCast_pow]; rfl
  rw [ha, ← Int.natCast_pow, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast] at hd
  rw [← Int.natCast_pow, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact (hc.pow_left d).dvd_of_dvd_mul_left hd

private theorem difference_cancel {q i j d : Nat} (hq : 2 ≤ q) (hij : i < j) (x : Int)
    (hd : (q:Int)^(i+d) ∣ ((q:Int)^j - (q:Int)^i)*x) : (q:Int)^d ∣ x := by
  have hp : (q:Int)^i ≠ 0 := by
    have : 0 < q^i := Nat.pow_pos (by omega)
    rw [← Int.natCast_pow]
    omega
  have h : (q:Int)^j - (q:Int)^i = (q:Int)^i * ((q:Int)^(j-i)-1) := by
    rw [Int.mul_sub, ← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij), Int.mul_one]
  rw [h, Int.pow_add, Int.mul_assoc] at hd
  exact cancel_pow hq (by omega : 0 < j-i) d x (Int.dvd_of_mul_dvd_mul_left hp hd)

/-- If the precision test succeeds, any two admissible multisets have
the same number of ones modulo q^h. Here f is their difference polynomial. -/
theorem polynomial_recovery {q : Nat} (hq : 2 ≤ q) (m : Nat) (b : Nat → Nat) (h : Nat)
    (he : enough m b h) (f : Int → Int) (hf : Polynomial f)
    (hs : ∀ i, 1 ≤ i → i ≤ m → (q:Int)^min h (b i) ∣ f ((q:Int)^i)) :
    (q:Int)^h ∣ f 0 := by
  induction m generalizing b h f with
  | zero =>
    rw [enough] at he
    rw [he, Int.pow_zero]
    exact Int.one_dvd _
  | succ m ih =>
    rw [enough] at he
    split at he
    · rename_i hsel
      have hm := hs (m+1) (by omega) (by omega)
      rw [Nat.min_eq_left hsel] at hm
      obtain ⟨g,hg,eg⟩ := divide hf ((q:Int)^(m+1))
      have hg0 : (q:Int)^(h-(m+1)) ∣ g 0 := by
        apply ih _ _ he g hg
        intro i hi hi'
        let d := min (h-(m+1)) (b i-i)
        by_cases hzero : d = 0
        · change (q:Int)^d ∣ _
          rw [hzero, Int.pow_zero]
          exact Int.one_dvd _
        apply difference_cancel hq (by omega : i < m+1)
        have hd : i+d ≤ min h (b i) := by unfold d at *; omega
        have hv := Int.dvd_sub
          (Int.dvd_trans (divides_pow q hd) (hs i hi (by omega)))
          (Int.dvd_trans (divides_pow q (show i+d ≤ h by omega)) hm)
        rw [eg ((q:Int)^i), Int.add_comm, Int.add_sub_cancel] at hv
        exact hv
      rw [eg 0, Int.sub_zero]
      apply Int.dvd_add hm
      apply Int.dvd_trans (divides_pow q (show h ≤ m+1+(h-(m+1)) by omega))
      rw [Int.pow_add]
      exact Int.mul_dvd_mul (Int.dvd_refl _) hg0
    · exact ih _ _ he f hf (fun i hi hi' => hs i hi (by omega))

open PowerMoments

/-- Evaluate the polynomial of multiplicities. Its value at q^i is C_i,
and its value at 0 is the number of ones. -/
def evaluate : List (Nat × Nat) → Int → Int
  | [], _ => 0
  | (r,b) :: xs, x => (b:Int) * x^r + evaluate xs x

private theorem monomial (r : Nat) : Polynomial (fun x => x^r) := by
  induction r with
  | zero => simp only [Int.pow_zero]; exact .const 1
  | succ r ih => simp only [Int.pow_succ]; exact ih.mul .id

theorem polynomial_of_entries (xs : List (Nat × Nat)) : Polynomial (evaluate xs) := by
  induction xs with
  | nil => exact .const 0
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    exact ((Polynomial.const (b:Int)).mul (monomial r)).add ih

theorem difference (xs ys : List (Nat × Nat)) :
    Polynomial (fun x => evaluate xs x - evaluate ys x) := by
  have hc := (polynomial_of_entries xs).add
    ((Polynomial.const (-1)).mul (polynomial_of_entries ys))
  simpa [Int.sub_eq_add_neg] using hc

theorem at_zero (xs : List (Nat × Nat)) : evaluate xs 0 = (ones xs:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨r,b⟩; cases r <;> simp [evaluate, ones, ih, Int.pow_succ]

theorem at_two (xs : List (Nat × Nat)) (i : Nat) : evaluate xs (2^i) = (moment xs i:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    simp only [evaluate, moment, ih, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]
    rfl

private theorem at_copies (xs : List (Nat × Nat)) (a : Nat) (x : Int) :
    evaluate (copies a xs) x = (a:Int) * evaluate xs x := by
  induction xs with
  | nil => simp [copies,evaluate]
  | cons y xs ih =>
    rcases y with ⟨r,b⟩
    unfold copies at *
    rw [List.map_cons, evaluate, ih, evaluate, Int.mul_add, Int.natCast_mul, Int.mul_assoc]

private theorem at_double (xs : List (Nat × Nat)) (x : Int) :
    evaluate (double xs) x = x * evaluate xs x := by
  induction xs with
  | nil => simp [double,evaluate]
  | cons y xs ih =>
    rcases y with ⟨r,b⟩
    unfold double at *
    rw [List.map_cons, evaluate, ih, evaluate, Int.pow_succ]
    grind

private theorem at_append (xs ys : List (Nat × Nat)) (x : Int) :
    evaluate (xs ++ ys) x = evaluate xs x + evaluate ys x := by
  induction xs with
  | nil => simp [evaluate]
  | cons y xs ih => rcases y with ⟨r,b⟩; simp [evaluate, ih, Int.add_assoc]

private theorem multiply (xs ys : List (Nat × Nat)) (a : Nat) (x : Int) :
    evaluate (copies a xs ++ double ys) x - evaluate (copies a ys ++ double xs) x =
    ((a:Int) - x) * (evaluate xs x - evaluate ys x) := by
  rw [at_append, at_append, at_copies, at_copies, at_double, at_double]
  grind

/-- The polynomial (1-X) times the product of the retained factors q^i-X,
scaled to make its constant coefficient q^(h-1). -/
private theorem witness {q : Nat} (m : Nat) (b : Nat → Nat) (h : Nat)
    (he : ¬enough m b h) :
    ∃ xs ys : List (Nat × Nat), let f := fun x => evaluate xs x - evaluate ys x
      f 0 = (q:Int)^(h-1) ∧ f 1 = 0 ∧
      (∀ i, 1 ≤ i → i ≤ m → (q:Int)^(b i) ∣ f ((q:Int)^i) ∧
        (h ≤ b i → f ((q:Int)^i) = 0)) ∧
      (∀ i, m < i → (q:Int)^(h-1) ∣ f ((q:Int)^i)) := by
  induction m generalizing b h with
  | zero =>
    refine ⟨[(0,q^(h-1))],[(1,q^(h-1))],?_,?_,?_,?_⟩
    · simp [evaluate]
    · simp [evaluate]
    · intro i hi hu; omega
    · intro i _
      simp only [evaluate, Int.natCast_pow, Int.pow_zero, Int.pow_one, Int.add_zero, Int.mul_one]
      exact Int.dvd_sub (Int.dvd_refl _) (Int.dvd_mul_right _ _)
  | succ m ih =>
    rw [enough] at he
    split at he
    · rename_i hsel
      have hp : m+1 < h := by
        by_cases hl : h ≤ m+1
        · rw [Nat.sub_eq_zero_of_le hl] at he
          exact (he (enough_zero _ _)).elim
        omega
      obtain ⟨xs,ys,h0,h1,hs,hu⟩ := ih _ _ he
      have heq : h-1 = m+1 + (h-(m+1)-1) := by omega
      refine ⟨copies (q^(m+1)) xs ++ double ys, copies (q^(m+1)) ys ++ double xs,
        ?_,?_,?_,?_⟩
      all_goals dsimp only at h0 h1 hs hu ⊢
      · rw [multiply, Int.sub_zero, h0, Int.natCast_pow, ← Int.pow_add, ← heq]
      · rw [multiply, h1, Int.mul_zero]
      · intro i hi hi'
        rw [multiply, Int.natCast_pow]
        by_cases hm : i = m+1
        · rw [hm, Int.sub_self, Int.zero_mul]
          exact ⟨Int.dvd_zero _, fun _ => rfl⟩
        have hh := hs i hi (by omega)
        by_cases hh' : h ≤ b i
        · rw [hh.2 (by omega), Int.mul_zero]
          exact ⟨Int.dvd_zero _, fun _ => rfl⟩
        refine ⟨?_, fun hhit => (hh' hhit).elim⟩
        apply Int.dvd_trans (divides_pow q (show b i ≤ i+(b i-i) by omega))
        rw [Int.pow_add]
        exact Int.mul_dvd_mul (Int.dvd_sub (divides_pow q hi') (Int.dvd_refl _)) hh.1
      · intro i hi
        rw [multiply, Int.natCast_pow]
        apply Int.dvd_trans (divides_pow q (Nat.le_of_eq heq))
        rw [Int.pow_add]
        exact Int.mul_dvd_mul (Int.dvd_sub (Int.dvd_refl _) (divides_pow q (by omega)))
          (hu i (by omega))
    · rename_i hskip
      obtain ⟨xs,ys,h0,h1,hs,hu⟩ := ih _ _ he
      refine ⟨xs,ys,h0,h1,?_,fun i hi => hu i (by omega)⟩
      intro i hi hi'
      by_cases hm : i = m+1
      · subst i
        exact ⟨Int.dvd_trans (divides_pow q (by omega)) (hu (m+1) (by omega)),
          fun hh => (hskip hh).elim⟩
      exact hs i hi (by omega)

/-- A natural-number formulation of the supplied power sums. -/
def sumAt (q i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (r,b) :: xs => b * (q^r)^i + sumAt q i xs

theorem sumAt_eval (q i : Nat) (xs : List (Nat × Nat)) :
    evaluate xs ((q:Int)^i) = (sumAt q i xs:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,b⟩
    simp only [evaluate, sumAt, ih, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]

private theorem mod_iff (q d x y : Nat) :
    x % q^d = y % q^d ↔ (q:Int)^d ∣ (x:Int) - (y:Int) := by
  rw [← Int.ofNat_inj, Int.natCast_emod, Int.natCast_emod, Int.natCast_pow,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

theorem recovery {q : Nat} (hq : 2 ≤ q) (m : Nat) (b : Nat → Nat) (h : Nat)
    (he : enough m b h) (xs ys : List (Nat × Nat))
    (hs : ∀ i, 1 ≤ i → i ≤ m → sumAt q i xs % q^b i = sumAt q i ys % q^b i) :
    ones xs % q^h = ones ys % q^h := by
  rw [mod_iff, ← at_zero, ← at_zero]
  apply polynomial_recovery hq m b h he _ (difference xs ys)
  intro i hi hi'
  rw [sumAt_eval, sumAt_eval]
  exact Int.dvd_trans (divides_pow q (Nat.min_le_right _ _)) ((mod_iff _ _ _ _).mp (hs i hi hi'))

theorem failure {q : Nat} (hq : 2 ≤ q) (m : Nat) (b : Nat → Nat) (h : Nat)
    (he : ¬enough m b h) :
    ∃ xs ys : List (Nat × Nat),
      sumAt q 0 xs = sumAt q 0 ys ∧
      (∀ i, 1 ≤ i → i ≤ m → sumAt q i xs % q^b i = sumAt q i ys % q^b i ∧
        (h ≤ b i → sumAt q i xs = sumAt q i ys)) ∧
      ones xs = ones ys + q^(h-1) ∧ ones xs % q^h ≠ ones ys % q^h := by
  obtain ⟨xs,ys,h0,h1,hs,_⟩ := witness (q:=q) m b h he
  dsimp only at h0 h1 hs
  rw [at_zero, at_zero, ← Int.natCast_pow] at h0
  refine ⟨xs,ys,?_,?_,by omega,?_⟩
  · rw [← Int.ofNat_inj, ← sumAt_eval, ← sumAt_eval, Int.pow_zero]
    omega
  · intro i hi hi'
    have hh := hs i hi hi'
    rw [sumAt_eval, sumAt_eval] at hh
    refine ⟨(mod_iff _ _ _ _).mpr hh.1, fun hsel => ?_⟩
    have := hh.2 hsel
    omega
  · intro heq
    rw [mod_iff, h0, ← Int.natCast_pow, Int.natCast_dvd_natCast] at heq
    have hp : 0 < h := by
      by_cases hz : h=0
      · exact (he (hz.symm ▸ enough_zero m b)).elim
      omega
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.pow_pos (by omega)) heq)
      (Nat.pow_lt_pow_right hq (by omega))

/-- The criterion is unchanged by supplying the exact size. -/
theorem criterion {q : Nat} (hq : 2 ≤ q) (m : Nat) (b : Nat → Nat) (h : Nat) :
    enough m b h ↔
    ∀ xs ys : List (Nat × Nat), sumAt q 0 xs = sumAt q 0 ys →
      (∀ i, 1 ≤ i → i ≤ m → sumAt q i xs % q^b i = sumAt q i ys % q^b i) →
      ones xs % q^h = ones ys % q^h := by
  constructor
  · exact fun he xs ys _ => recovery hq m b h he xs ys
  · intro hall
    apply Classical.byContradiction
    intro he
    obtain ⟨xs,ys,h0,hs,_,hn⟩ := failure hq m b h he
    exact hn (hall xs ys h0 (fun i hi hi' => (hs i hi hi').1))

/-! Exact orders. The list of orders represents a finite set and may
include zero. Its sum is the exponent in the largest uniform modulus.
The first lemma uses division at distinct integer roots. -/

private theorem roots_dvd {q : Nat} (hq : 2 ≤ q) (orders : List Nat)
    (hn : orders.Nodup) (f : Int → Int) (hf : Polynomial f)
    (hz : ∀ i ∈ orders, f ((q:Int)^i) = 0) : (q:Int)^orders.sum ∣ f 0 := by
  induction orders generalizing f with
  | nil =>
    rw [List.sum_nil, Int.pow_zero]
    exact Int.one_dvd _
  | cons i orders ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨g,hg,eg⟩ := divide hf ((q:Int)^i)
    have hi := hz i (by simp)
    have hd : (q:Int)^orders.sum ∣ g 0 := by
      apply ih hn.2 g hg
      intro j hj
      have he := eg ((q:Int)^j)
      rw [hz j (by simp [hj]), hi, Int.zero_add] at he
      have hne : (q:Int)^i - (q:Int)^j ≠ 0 := by
        have hij : i ≠ j := by rintro rfl; exact hn.1 hj
        rw [← Int.natCast_pow, ← Int.natCast_pow]
        by_cases h : i < j
        · have := Nat.pow_lt_pow_right hq h
          omega
        · have := Nat.pow_lt_pow_right hq (show j < i by omega)
          omega
      exact (Int.mul_eq_zero.mp he.symm).resolve_left hne
    rw [eg 0, hi, Int.zero_add, Int.sub_zero, List.sum_cons, Int.pow_add]
    exact Int.mul_dvd_mul (Int.dvd_refl _) hd

/-- Multiply the difference polynomial 1-X by q^i-X for each given order.
The two sides have equal sizes even if order zero was not supplied. -/
theorem exact_pair (q : Nat) (orders : List Nat) :
    ∃ xs ys : List (Nat × Nat), sumAt q 0 xs = sumAt q 0 ys ∧
      (∀ i ∈ orders, sumAt q i xs = sumAt q i ys) ∧
      ones xs = ones ys + q^orders.sum := by
  have pair : ∃ xs ys : List (Nat × Nat),
      let f := fun x => evaluate xs x - evaluate ys x
      f 0 = (q:Int)^orders.sum ∧ f 1 = 0 ∧ ∀ i ∈ orders, f ((q:Int)^i) = 0 := by
    induction orders with
    | nil =>
      refine ⟨[(0,1)], [(1,1)], ?_⟩
      simp [evaluate]
    | cons i orders ih =>
      obtain ⟨xs,ys,h0,h1,hz⟩ := ih
      dsimp only at h0 h1 hz
      refine ⟨copies (q^i) xs ++ double ys, copies (q^i) ys ++ double xs, ?_, ?_, ?_⟩
      all_goals dsimp only
      · rw [multiply, Int.sub_zero, h0, Int.natCast_pow, List.sum_cons, Int.pow_add]
      · rw [multiply, h1, Int.mul_zero]
      · intro j hj
        rw [multiply, Int.natCast_pow]
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [Int.sub_self, Int.zero_mul]
        · rw [hz j hj, Int.mul_zero]
  obtain ⟨xs,ys,h0,h1,hz⟩ := pair
  dsimp only at h0 h1 hz
  rw [at_zero, at_zero, ← Int.natCast_pow] at h0
  refine ⟨xs,ys,?_,?_,by omega⟩
  · rw [← Int.ofNat_inj, ← sumAt_eval, ← sumAt_eval, Int.pow_zero]
    omega
  · intro i hi
    have hh := hz i hi
    rw [sumAt_eval, sumAt_eval] at hh
    omega

private theorem mod_dvd (d x y : Nat) :
    x % d = y % d ↔ (d:Int) ∣ (x:Int) - (y:Int) := by
  simpa only [Int.pow_one, Nat.pow_one] using mod_iff d 1 x y

theorem exact_recovery {q : Nat} (hq : 2 ≤ q) (orders : List Nat)
    (hn : orders.Nodup) {d : Nat} (hd : d ∣ q^orders.sum)
    (xs ys : List (Nat × Nat)) (he : ∀ i ∈ orders, sumAt q i xs = sumAt q i ys) :
    ones xs % d = ones ys % d := by
  rw [mod_dvd, ← at_zero, ← at_zero]
  apply Int.dvd_trans (Int.natCast_dvd_natCast.mpr hd)
  rw [Int.natCast_pow]
  apply roots_dvd hq orders hn _ (difference xs ys)
  intro i hi
  rw [sumAt_eval, sumAt_eval, he i hi, Int.sub_self]

/-- Exact orders, with equality of the multiset sizes also supplied. -/
theorem exact_modulus_with_size {q : Nat} (hq : 2 ≤ q) (orders : List Nat)
    (hn : orders.Nodup) (d : Nat) :
    (∀ xs ys : List (Nat × Nat), sumAt q 0 xs = sumAt q 0 ys →
      (∀ i ∈ orders, sumAt q i xs = sumAt q i ys) →
      ones xs % d = ones ys % d) ↔ d ∣ q^orders.sum := by
  constructor
  · intro hall
    obtain ⟨xs,ys,hs,he,ho⟩ := exact_pair q orders
    have hd := (mod_dvd _ _ _).mp (hall xs ys hs he)
    rw [ho, Int.natCast_add, Int.add_comm, Int.add_sub_cancel,
      Int.natCast_dvd_natCast] at hd
    exact hd
  · exact fun hd xs ys _ => exact_recovery hq orders hn hd xs ys

/-- Corollary on exact power sums for arbitrary finite sets of orders. -/
theorem exact_modulus {q : Nat} (hq : 2 ≤ q) (orders : List Nat)
    (hn : orders.Nodup) (d : Nat) :
    (∀ xs ys : List (Nat × Nat), (∀ i ∈ orders, sumAt q i xs = sumAt q i ys) →
      ones xs % d = ones ys % d) ↔ d ∣ q^orders.sum := by
  constructor
  · intro hall
    exact (exact_modulus_with_size hq orders hn d).mp (fun xs ys _ => hall xs ys)
  · exact exact_recovery hq orders hn

#print axioms enough_zero
#print axioms polynomial_recovery
#print axioms polynomial_of_entries
#print axioms at_zero
#print axioms at_two
#print axioms sumAt_eval
#print axioms recovery
#print axioms failure
#print axioms criterion
#print axioms exact_pair
#print axioms exact_recovery
#print axioms exact_modulus_with_size
#print axioms exact_modulus

end PowerSamples
