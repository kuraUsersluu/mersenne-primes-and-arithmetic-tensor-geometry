import Std

/-!
# Exact detection from an equally divided block sum

At each coordinate the class 0 receives zero places. The first P % r
nonzero classes receive one more place than the last, where r is the
number of nonzero classes. The full Cartesian product of targets is
available. The observer receives the sum modulo P, with an additive
integer error of magnitude at most E. Subtracting P copies of the
reference class is immaterial because every representative is allowed.

The criterion concerns arbitrary decoders of this single residue.
BlockResidue.stable treats one particular rule, based on distance
to the nearest integer, for a wider class of rounding conventions.
-/
namespace BalancedResidue

def places (P r u : Nat) : Nat :=
  if u = 0 then 0 else P/r + if u ≤ P%r then 1 else 0

def extra (P r : Nat) : Nat := if P%r = 0 then 0 else 1

def upper (P r : Nat) := P/r + extra P r

def lowerSum (P : Nat) : List Nat → Nat
  | [] => 0
  | r::rs => P/r + lowerSum P rs

def spread (P : Nat) : List Nat → Nat
  | [] => 0
  | r::rs => extra P r + spread P rs

def upperSum (P : Nat) (rs : List Nat) := lowerSum P rs + spread P rs

theorem upper_cons (P r : Nat) (rs : List Nat) :
    upperSum P (r::rs) = upper P r + upperSum P rs := by
  unfold upperSum upper
  rw [lowerSum, spread]
  omega

/-- The Boolean is true if at least one target class is zero.
The index n records the ordinary sum before taking a residue. -/
inductive Outcome (P : Nat) : List Nat → Bool → Nat → Prop where
  | nil : Outcome P [] false 0
  | cons {r u n rs b} : u ≤ r → Outcome P rs b n →
      Outcome P (r::rs) (decide (u = 0) || b) (places P r u + n)

/-- The predicate D accepts precisely the observations with no zero.
All integer representatives, including negative ones, are permitted. -/
def decodes (P E : Nat) (rs : List Nat) : Prop :=
  ∃ D : Int → Prop, ∀ b n, Outcome P rs b n →
    ∀ e k : Int, -(E:Int) ≤ e → e ≤ E → (D (n + e + k*P) ↔ b = false)

private theorem min_places {r : Nat} (hr : 0 < r) (P : Nat) : places P r r = P/r := by
  have hm := Nat.mod_lt P hr
  simp [places, Nat.ne_of_gt hr, Nat.not_le_of_gt hm]

private theorem max_places (r P : Nat) : places P r 1 = upper P r := by
  unfold upper places extra
  split
  · omega
  · split <;> split <;> omega

private theorem place_bounds {u : Nat} (hu : 0 < u) (P r : Nat) :
    P/r ≤ places P r u ∧ places P r u ≤ upper P r := by
  unfold places upper extra
  rw [if_neg (Nat.ne_of_gt hu)]
  split <;> split <;> omega

theorem upper_gt {P r n : Nat} (hr : 0 < r) :
    n < upper P r ↔ r*n < P := by
  have h := Nat.mod_add_div P r
  have h' := Nat.mod_lt P hr
  by_cases he : P%r = 0
  · rw [upper, extra, if_pos he, Nat.add_zero]
    rw [he, Nat.zero_add] at h
    constructor
    · intro hn
      have := Nat.mul_lt_mul_of_pos_left hn hr
      omega
    · intro hn
      exact Nat.lt_of_mul_lt_mul_left (show r*n < r*(P/r) by omega)
  rw [upper, extra, if_neg he, Nat.lt_succ_iff]
  constructor
  · intro hn
    have := Nat.mul_le_mul_left r hn
    omega
  · intro hn
    apply Classical.byContradiction
    intro hh
    have := Nat.mul_le_mul_left r (show P/r+1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

private theorem full_range {P n : Nat} {rs : List Nat} (hv : ∀ r ∈ rs, 0 < r)
    (hl : lowerSum P rs ≤ n) (hu : n ≤ upperSum P rs) : Outcome P rs false n := by
  induction rs generalizing n with
  | nil =>
    simp [upperSum, lowerSum, spread] at hu
    subst n
    exact Outcome.nil
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hv' (t) (ht : t ∈ rs) := hv t (by simp [ht])
    rw [lowerSum] at hl
    rw [upper_cons] at hu
    by_cases hn : n ≤ P/r + upperSum P rs
    · have h := Outcome.cons (Nat.le_refl r)
        (ih (n := n-P/r) hv' (by omega) (by omega))
      rw [min_places hr, show P/r+(n-P/r) = n by omega] at h
      simpa [Nat.ne_of_gt hr] using h
    · have he : upper P r ≤ P/r + 1 := by unfold upper extra; split <;> omega
      have hb : lowerSum P rs ≤ upperSum P rs := Nat.le_add_right _ _
      have h := Outcome.cons (show 1 ≤ r from hr)
        (ih (n := n-upper P r) hv' (by omega) (by omega))
      rw [max_places, show upper P r+(n-upper P r) = n by omega] at h
      simpa using h

theorem without_zero {P n : Nat} {rs : List Nat} (hv : ∀ r ∈ rs, 0 < r) :
    Outcome P rs false n ↔ lowerSum P rs ≤ n ∧ n ≤ upperSum P rs := by
  refine ⟨?_, fun h => full_range hv h.1 h.2⟩
  clear hv
  induction rs generalizing n with
  | nil =>
    intro h
    cases h
    simp [upperSum,lowerSum,spread]
  | cons r rs ih =>
    intro h
    generalize hfalse : false = b at h
    cases h with
    | @cons r u m rs b hu hs =>
      have hup : 0 < u := by
        apply Classical.byContradiction
        intro h
        simp [show u = 0 by omega] at hfalse
      simp [Nat.ne_of_gt hup] at hfalse
      subst b
      have h1 := ih hs
      have h2 := place_bounds hup P r
      rw [lowerSum,upper_cons]
      omega

private theorem skip {r P n : Nat} {rs : List Nat} (hr : r ∈ rs)
    (h : Outcome P (rs.erase r) false n) : Outcome P rs true n := by
  induction rs generalizing n with
  | nil => simp at hr
  | cons t rs ih =>
    by_cases he : t = r
    · subst t
      simp only [List.erase_cons_head] at h
      simpa [places] using Outcome.cons (Nat.zero_le r) h
    · simp only [List.erase_cons_tail (show ¬(t == r) by simp [he])] at h
      have hr' := (List.mem_cons.mp hr).resolve_left (Ne.symm he)
      generalize hfalse : false = b at h
      cases h with
      | @cons t u m _ b hu h' =>
        have hu' : 0 < u := by
          apply Classical.byContradiction
          intro hh
          simp [show u = 0 by omega] at hfalse
        simp [Nat.ne_of_gt hu'] at hfalse
        subst b
        simpa using Outcome.cons hu (ih hr' h')

theorem sums_erase {r : Nat} {rs : List Nat} (hr : r ∈ rs) (P : Nat) :
    lowerSum P rs = P/r + lowerSum P (rs.erase r) ∧
    upperSum P rs = upper P r + upperSum P (rs.erase r) ∧
    spread P rs = extra P r + spread P (rs.erase r) := by
  induction rs with
  | nil => simp at hr
  | cons t rs ih =>
    by_cases he : t = r
    · subst t
      simp only [List.erase_cons_head, lowerSum, upper_cons, spread, and_self]
    · specialize ih ((List.mem_cons.mp hr).resolve_left (Ne.symm he))
      rw [List.erase_cons_tail (show ¬(t == r) by simp [he])]
      simp only [lowerSum,upper_cons,spread]
      omega

private theorem with_zero {P n t : Nat} {rs : List Nat}
    (hp : ∀ r ∈ rs, 0 < r)
    (hv : ∀ r ∈ rs, t < upper P r)
    (h : Outcome P rs true n) : n+t < upperSum P rs := by
  induction rs generalizing n with
  | nil => cases h
  | cons r rs ih =>
    have hr := hv r (by simp)
    have ht (s) (hs : s ∈ rs) := hv s (by simp [hs])
    have hp' (s) (hs : s ∈ rs) := hp s (by simp [hs])
    generalize htrue : true = b at h
    cases h with
    | @cons r u m rs b hu hs =>
      rw [upper_cons]
      cases b with
      | true =>
        have hm := ih hp' ht hs
        by_cases hu' : u = 0
        · simp [hu',places]; omega
        · have := place_bounds (Nat.pos_of_ne_zero hu') P r
          omega
      | false =>
        simp at htrue
        subst u
        have hm := (without_zero hp').mp hs
        simp [places]
        omega


/-- The accepted interval around the possible sums with no zero,
extended periodically to all representatives. -/
def accepts (P E : Nat) (rs : List Nat) (x : Int) : Prop :=
  ∃ k : Int, (lowerSum P rs : Int) - E ≤ x + k*P ∧ x + k*P ≤ (upperSum P rs : Int) + E

theorem distinguish {P E m : Nat} {rs : List Nat} (hm : 2 ≤ m)
    (hv : ∀ r ∈ rs, 0 < r ∧ r ≤ m) (hc : 2*lowerSum P rs ≤ P)
    (hs : m*(spread P rs+2*E) < P)
    (b : Bool) (n : Nat) (h : Outcome P rs b n)
    (e k : Int) (hl : -(E:Int) ≤ e) (hu : e ≤ E) :
    accepts P E rs (n + e + k*P) ↔ b = false := by
  have hp (r) (hr : r ∈ rs) := (hv r hr).1
  cases b with
  | false =>
    have hn := (without_zero hp).mp h
    refine ⟨fun _ => rfl, fun _ => ⟨-k,?_⟩⟩
    rw [Int.neg_mul]
    omega
  | true =>
    have hx (r) (hr : r ∈ rs) : spread P rs + 2*E < upper P r :=
      (upper_gt (hp _ hr)).mpr (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hv _ hr).2) hs)
    have hmiss := with_zero hp hx h
    unfold upperSum at hmiss
    have hsize := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) hs
    refine iff_of_false ?_ (by decide)
    rintro ⟨i,hi,hj⟩
    unfold upperSum at hj
    have he : n + e + k*P + i*P = n + e + (k+i)*P := by grind
    rw [he] at hi hj
    by_cases hk : k+i ≤ 0
    · have hmul := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg P)
      rw [Int.zero_mul] at hmul
      omega
    · have hmul := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k+i by omega) (Int.natCast_nonneg P)
      rw [Int.one_mul] at hmul
      omega

/-- Failure of the strict inequality supplies an explicit ambiguity.
Its two targets can be chosen with zero or one occurrence of zero.
No cap on the reciprocal sum is needed in this direction. -/
theorem ambiguity {P E m : Nat} {rs : List Nat} (hm : m ∈ rs)
    (hv : ∀ r ∈ rs, 0 < r) (hs : P ≤ m*(spread P rs+2*E)) :
    ¬ decodes P E rs := by
  have hb : upper P m ≤ spread P rs + 2*E :=
    Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hs ((upper_gt (hv m hm)).mp h))
  obtain ⟨hl,hu,_⟩ := sums_erase hm P
  let n := min (lowerSum P rs) (upperSum P (rs.erase m))
  have hx : lowerSum P rs ≤ upperSum P rs := Nat.le_add_right _ _
  have hy : lowerSum P (rs.erase m) ≤ upperSum P (rs.erase m) := Nat.le_add_right _ _
  have hle := Nat.min_le_left (lowerSum P rs) (upperSum P (rs.erase m))
  have hg : lowerSum P rs ≤ n+2*E := by
    have hi : upperSum P rs = lowerSum P rs + spread P rs := rfl
    unfold n
    omega
  have h₀ : Outcome P rs false (lowerSum P rs) := full_range hv (Nat.le_refl _) hx
  have h₁ : Outcome P rs true n := by
    apply skip hm
    apply full_range (fun u hu => hv u (List.mem_of_mem_erase hu))
    · have hmin : lowerSum P (rs.erase m) ≤ lowerSum P rs := by
        rw [hl]
        exact Nat.le_add_left _ _
      exact Nat.le_min_of_le_of_le hmin hy
    · exact Nat.min_le_right _ _
  rintro ⟨D,hD⟩
  have h₀' := (hD false _ h₀ (-E) 0 (by omega) (by omega)).mpr rfl
  have hle' : n ≤ lowerSum P rs := hle
  have h₁' := hD true _ h₁ (lowerSum P rs - (E:Int) - n) 0 (by omega) (by omega)
  rw [show (n:Int) + (lowerSum P rs - (E:Int) - n) = lowerSum P rs + -(E:Int) by omega] at h₁'
  exact Bool.false_ne_true (h₁'.mp h₀').symm

theorem criterion {P E m : Nat} {rs : List Nat} (hm : 2 ≤ m)
    (hmem : m ∈ rs) (hv : ∀ r ∈ rs, 0 < r ∧ r ≤ m)
    (hc : 2*lowerSum P rs ≤ P) :
    decodes P E rs ↔ m * (spread P rs + 2*E) < P := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun hn => ambiguity hmem (fun _ hr => (hv _ hr).1) hn h
  · intro hs
    exact ⟨accepts P E rs, distinguish hm hv hc hs⟩

#print axioms without_zero
#print axioms distinguish
#print axioms ambiguity
#print axioms criterion


/-- With common denominator L, the total reciprocal weight is weight L rs / L. -/
def weight (L : Nat) : List Nat → Nat
  | [] => 0
  | r::rs => L/r + weight L rs

structure Block (L M : Nat) (rs : List Nat) : Prop where
  denominator : 0 < L
  entry : ∀ r ∈ rs, 2 ≤ r ∧ r ≤ M ∧ r ∣ L
  cap : 2 * weight L rs ≤ L

private theorem totals (P : Nat) {L M : Nat} {rs : List Nat} (hL : 0 < L)
    (hv : ∀ r ∈ rs, 2 ≤ r ∧ r ≤ M ∧ r ∣ L) :
    rs.length * L ≤ M * weight L rs ∧
    lowerSum P rs * L ≤ P * weight L rs ∧
    ∀ r ∈ rs, r < M → rs.length * L < M * weight L rs := by
  induction rs with
  | nil => simp [weight,lowerSum]
  | cons t rs ih =>
    specialize ih (fun r hr => hv r (by simp [hr]))
    obtain ⟨ht,hb,hd⟩ := hv t (by simp)
    have ht' : 0 < t := by omega
    have hw : t*(L/t) = L := Nat.mul_div_cancel' hd
    have hwu : L ≤ M*(L/t) := by
      have := Nat.mul_le_mul_right (L/t) hb
      omega
    have hc : P/t * L ≤ P*(L/t) := by
      have hh := Nat.mul_le_mul_right (L/t) (Nat.div_mul_le_self P t)
      rw [Nat.mul_assoc, hw] at hh
      exact hh
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,weight,lowerSum,Nat.add_mul,
      Nat.mul_add M,Nat.mul_add P]
    refine ⟨by omega,by omega,?_⟩
    intro r hr hr'
    rcases List.mem_cons.mp hr with h | h
    · subst r
      have hpos := Nat.div_pos (Nat.le_of_dvd hL hd) ht'
      have := Nat.mul_lt_mul_of_pos_right hr' hpos
      omega
    · have := ih.2.2 r h hr'
      omega

theorem Block.bounds {L M : Nat} {rs : List Nat} (h : Block L M rs) (P : Nat) :
    rs.length ≤ M/2 ∧ 2 * lowerSum P rs ≤ P ∧
    ∀ r ∈ rs, r < M → 2 * rs.length < M := by
  obtain ⟨hl,hs,hc⟩ := totals P h.denominator h.entry
  have hm := Nat.mul_le_mul_left M h.cap
  have hp := Nat.mul_le_mul_left P h.cap
  rw [Nat.mul_left_comm M 2] at hm
  rw [Nat.mul_left_comm P 2] at hp
  refine ⟨?_,?_,?_⟩
  · have hu : 2*rs.length ≤ M := by
      apply Nat.le_of_mul_le_mul_right _ h.denominator
      rw [Nat.mul_assoc]
      omega
    omega
  · apply Nat.le_of_mul_le_mul_right _ h.denominator
    rw [Nat.mul_assoc]
    omega
  · intro r hr hs'
    have := hc r hr hs'
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    rw [Nat.mul_assoc]
    omega

theorem block_criterion {P E m L : Nat} {rs : List Nat}
    (h : Block L m rs) (hm : m ∈ rs) :
    decodes P E rs ↔ m * (spread P rs + 2*E) < P := by
  have hv (r) (hr : r ∈ rs) : 0 < r ∧ r ≤ m := by
    have := h.entry r hr
    omega
  exact criterion (h.entry m hm).1 hm hv (h.bounds P).2.1

private theorem spread_le (P : Nat) (rs : List Nat) : spread P rs ≤ rs.length := by
  induction rs with
  | nil => simp [spread]
  | cons r rs ih =>
    rw [spread,List.length_cons]
    unfold extra
    split <;> omega

private theorem spread_lt {P r : Nat} {rs : List Nat} (hr : r ∈ rs) (hd : r ∣ P) :
    spread P rs < rs.length := by
  have he := (sums_erase hr P).2.2
  rw [extra, if_pos (Nat.mod_eq_zero_of_dvd hd), Nat.zero_add] at he
  have hl := spread_le P (rs.erase r)
  rw [List.length_erase_of_mem hr] at hl
  have := List.length_pos_of_mem hr
  omega

theorem empty_decodes (P E : Nat) : decodes P E [] := by
  refine ⟨fun _ => True, ?_⟩
  intro b n h e k hl hu
  cases h
  simp

theorem largest {rs : List Nat} (hs : rs ≠ []) :
    ∃ m ∈ rs, ∀ r ∈ rs, r ≤ m := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    by_cases he : rs = []
    · subst rs
      exact ⟨r,by simp,by simp⟩
    obtain ⟨m,hm,hb⟩ := ih he
    by_cases h : r ≤ m
    · exact ⟨m,by simp [hm],by simpa [h] using hb⟩
    · refine ⟨r,by simp,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with h'|h'
      · omega
      · have := hb t h'
        omega

theorem local_block {L M m : Nat} {rs : List Nat} (h : Block L M rs)
    (hm : ∀ r ∈ rs, r ≤ m) : Block L m rs :=
  ⟨h.denominator, fun r hr => ⟨(h.entry r hr).1, hm r hr, (h.entry r hr).2.2⟩, h.cap⟩

/-- A common modulus for all blocks, including the endpoint. -/
theorem common {P E L M : Nat} {rs : List Nat} (h : Block L M rs)
    (hp : M*(M/2+2*E) ≤ P) : decodes P E rs := by
  by_cases hnil : rs = []
  · subst rs
    exact empty_decodes _ _
  obtain ⟨m,hm,ht⟩ := largest hnil
  obtain ⟨hm',hum,_⟩ := h.entry m hm
  apply (block_criterion (local_block h ht) hm).mpr
  have hk : 0 < M/2+2*E := by omega
  have hb := Nat.le_trans (spread_le P rs) (h.bounds P).1
  have hu := Nat.mul_le_mul_left m
    (show spread P rs + 2*E ≤ M/2 + 2*E by omega)
  by_cases he : m = M
  · subst m
    by_cases hv : P = M*(M/2+2*E)
    · have hdiv : M ∣ P := ⟨_,hv⟩
      have := spread_lt hm hdiv
      have hlen := (h.bounds P).1
      have hlt := Nat.mul_lt_mul_of_pos_left
        (show spread P rs + 2*E < M/2+2*E by omega) (show 0 < M by omega)
      omega
    · omega
  · have := Nat.mul_lt_mul_of_pos_right (show m < M by omega) hk
    omega

theorem equal_block {m M : Nat} (hm : 2 ≤ m) (hM : m ≤ M) :
    Block m M (List.replicate (m/2) m) := by
  have hpos : 0 < m := by omega
  refine ⟨hpos,?_,?_⟩
  · intro r hr
    have hr' := (List.mem_replicate.mp hr).2
    subst r
    exact ⟨hm,hM,Nat.dvd_refl _⟩
  · have hw (k : Nat) : weight m (List.replicate k m) = k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, weight, Nat.div_self hpos, ih]
        omega
    rw [hw]
    omega

theorem equal_spread {m P : Nat} (hd : ¬m ∣ P) (k : Nat) :
    spread P (List.replicate k m) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,spread,extra,if_neg (fun h => hd (Nat.dvd_of_mod_eq_zero h)),ih]
    omega

/-- A repeated alphabet of size m+1 gives the obstruction. -/
theorem equal_failure {m E P : Nat} (hm : 2 ≤ m) (hd : ¬m ∣ P)
    (hp : P ≤ m*(m/2+2*E)) : ¬decodes P E (List.replicate (m/2) m) := by
  have hs : m ∈ List.replicate (m/2) m := List.mem_replicate.mpr ⟨by omega,rfl⟩
  rw [block_criterion (equal_block hm (Nat.le_refl m)) hs, equal_spread hd]
  omega

def universal (P E M : Nat) := ∀ L rs, Block L M rs → decodes P E rs

/-- Exact threshold T such that every modulus P ≥ T works, at every
allowed alphabet size up to M, for arbitrary errors of magnitude ≤ E. -/
theorem cutoff {M E T : Nat} (hm : 2 ≤ M) :
    (∀ P, 0 < P → T ≤ P → universal P E M) ↔ M*(M/2+2*E) ≤ T := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro ht
    let P := M*(M/2+2*E)-1
    have hk := Nat.mul_le_mul_left M (show 1 ≤ M/2+2*E by omega)
    rw [Nat.mul_one] at hk
    have hP : P+1 = M*(M/2+2*E) := by unfold P; omega
    have hd : ¬ M ∣ P := by
      intro hd
      have he : M ∣ P+1 := ⟨_,hP⟩
      have h₁ : M ∣ 1 := by
        have := Nat.dvd_sub he hd
        rwa [Nat.add_sub_cancel_left] at this
      have := Nat.le_of_dvd (by decide : 0 < 1) h₁
      omega
    exact equal_failure hm hd (by omega) (h P (by omega) (by omega) M _
      (equal_block hm (Nat.le_refl M)))
  · intro ht P _ hP L rs h
    exact common h (by omega)

#print axioms Block.bounds
#print axioms block_criterion
#print axioms common
#print axioms equal_failure
#print axioms cutoff

end BalancedResidue
