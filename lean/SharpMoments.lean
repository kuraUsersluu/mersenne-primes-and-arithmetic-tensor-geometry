import MomentPrecision

/-!
Each individual precision is necessary when the other moments through
order m are supplied exactly. The proof constructs two multisets with a
single missing equality by induction, adjoining the root 2^j at step j.
-/
namespace PowerMoments

private def gap (x y d : Nat) : Prop :=
  x % 2^d = y % 2^d ∧ x % 2^(d+1) ≠ y % 2^(d+1)

private theorem cancel_add (x y z d : Nat) :
    (x+z) % 2^d = (y+z) % 2^d ↔ x % 2^d = y % 2^d := by
  refine ⟨fun h => ?_, Nat.add_mod_eq_add_mod_right _⟩
  have hh := Nat.add_mod_eq_add_mod_right (2^d-z%2^d) h
  have hz : z + (2^d-z%2^d) = 2^d*(z/2^d+1) := by
    have h1 := Nat.mod_add_div z (2^d)
    have h2 := Nat.mod_lt z (Nat.two_pow_pos d)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [Nat.add_assoc, Nat.add_assoc, hz, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left] at hh
  exact hh

private theorem times_pow (x y a d : Nat) :
    (2^a*x) % 2^(a+d) = (2^a*y) % 2^(a+d) ↔ x % 2^d = y % 2^d := by
  rw [Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      Nat.mul_left_cancel_iff (Nat.two_pow_pos a)]

private theorem gap_scale (x y a d : Nat) (h : gap x y d) :
    gap (2^a*x) (2^a*y) (a+d) := by
  rw [gap, Nat.add_assoc, times_pow, Ne, times_pow]
  exact h

private theorem gap_ordered (x y a b d : Nat) (h : gap x y d) (hl : a < b) :
    gap (2^a*x+2^b*y) (2^a*y+2^b*x) (a+d) := by
  have hs := gap_scale x y a d h
  have he := (times_pow y x b d).mpr h.1.symm
  have small (r : Nat) (hr : r ≤ b+d) : (2^b*y) % 2^r = (2^b*x) % 2^r := by
    have hd := Nat.pow_dvd_pow 2 hr
    rw [← Nat.mod_mod_of_dvd _ hd, he, Nat.mod_mod_of_dvd _ hd]
  constructor
  · rw [Nat.add_mod_eq_add_mod_left _ (small (a+d) (by omega)), cancel_add]
    exact hs.1
  · rw [Nat.add_mod_eq_add_mod_left _ (small (a+d+1) (by omega)), Ne, cancel_add]
    exact hs.2

private theorem gap_step (x y a b d : Nat) (h : gap x y d) (hne : a ≠ b) :
    gap (2^a*x+2^b*y) (2^a*y+2^b*x) (min a b+d) := by
  by_cases hl : a < b
  · rw [Nat.min_eq_left (by omega : a ≤ b)]
    exact gap_ordered x y a b d h hl
  rw [Nat.min_eq_right (by omega : b ≤ a), Nat.add_comm (2^a*x), Nat.add_comm (2^a*y)]
  exact gap_ordered y x b a d ⟨h.1.symm, Ne.symm h.2⟩ (by omega)

/-- The exponent of two in the number of ones on the first side.
Before the omitted root k, its contribution still has to be removed. -/
private def power (m k : Nat) := triangle m + (if m < k then k else 0) - 1

private theorem power_step {m k : Nat} (hk : 0 < k) (hne : m+1 ≠ k) :
    power (m+1) k = m+1 + power m k ∧
    power (m+1) k - triangle (m+1-k) = min (m+1) k + (power m k - triangle (m-k)) := by
  have hmono : triangle (m-k) ≤ triangle m := by
    have hh := Nat.mul_le_mul (Nat.sub_le m k) (Nat.succ_le_succ (Nat.sub_le m k))
    rw [← twice_triangle, ← twice_triangle] at hh
    omega
  unfold power
  rw [triangle]
  by_cases hl : m+1 < k
  · rw [if_pos hl, if_pos (by omega : m < k), show m+1-k = 0 by omega,
        show m-k = 0 by omega, triangle]
    omega
  · have hm : k ≤ m := by omega
    have ht : triangle (m-k) < triangle m := by
      have hh := Nat.mul_lt_mul_of_pos_right (by omega : m-k < m) (by omega : 0 < m-k+1)
      have hh' := Nat.mul_le_mul_left m (by omega : m-k+1 ≤ m+1)
      rw [← twice_triangle] at hh'
      rw [← twice_triangle] at hh
      omega
    rw [if_neg hl, if_neg (by omega : ¬m < k), show m+1-k = m-k+1 by omega, triangle]
    omega

private theorem witnesses (m k : Nat) (hk : 0 < k) :
    ∃ xs ys : List (Nat × Nat),
      (∀ i, i ≤ m → i ≠ k → moment xs i = moment ys i) ∧
      ones xs = 2^power m k ∧ ones ys = 0 ∧
      gap (moment xs k) (moment ys k) (power m k - triangle (m-k)) := by
  induction m with
  | zero =>
    refine ⟨[(0,2^(k-1))], [(1,2^(k-1))], ?_, ?_, rfl, ?_⟩
    · intro i hi _
      rw [show i=0 by omega]; rfl
    · simp [ones, power, triangle, hk]
    · have he : gap 1 (2^k) 0 := by
        have hd : 2 ∣ 2^k := Nat.pow_dvd_pow 2 hk
        simp [gap, Nat.mod_eq_zero_of_dvd hd, Nat.mod_one]
      simpa [moment, power, triangle, hk] using gap_scale 1 (2^k) (k-1) 0 he
  | succ m ih =>
    obtain ⟨xs,ys,hm,hx,hy,hg⟩ := ih
    by_cases he : m+1=k
    · subst k
      refine ⟨xs,ys, fun i hi hne => hm i (by omega) hne, ?_, hy, ?_⟩
      · rw [hx]; simp [power, triangle, Nat.add_comm]
      · simpa [power, triangle, Nat.add_comm] using hg
    · obtain ⟨hp,ht⟩ := power_step hk he
      refine ⟨copies (2^(m+1)) xs ++ double ys,
        copies (2^(m+1)) ys ++ double xs, ?_, ?_, ?_, ?_⟩
      · intro i hi hne
        simp only [moment_append, moment_copies, moment_double]
        by_cases h : i ≤ m
        · rw [hm i h hne]
        · rw [show i = m+1 by omega, Nat.add_comm]
      · simp [hx,hp,Nat.pow_add]
      · simp [hy]
      · simp only [moment_append, moment_copies, moment_double, ht]
        exact gap_step _ _ _ _ _ hg he

theorem sharp_precision {m k : Nat} (hk : 1 ≤ k) (hle : k ≤ m) :
    ∃ xs ys : List (Nat × Nat),
      (∀ i, i ≤ m → i ≠ k → moment xs i = moment ys i) ∧
      ones xs = 2^(triangle m - 1) ∧ ones ys = 0 ∧
      moment xs k % 2^(precision m k - 1) = moment ys k % 2^(precision m k - 1) ∧
      moment xs k % 2^precision m k ≠ moment ys k % 2^precision m k := by
  obtain ⟨xs,ys,hm,hx,hy,hg⟩ := witnesses m k hk
  have ht : triangle (m-k) < triangle m := by
    have hh := Nat.mul_lt_mul_of_pos_right (by omega : m-k < m) (by omega : 0 < m-k+1)
    have hh' := Nat.mul_le_mul_left m (by omega : m-k+1 ≤ m+1)
    rw [← twice_triangle] at hh'
    rw [← twice_triangle] at hh
    omega
  have hp : power m k = triangle m - 1 := by simp [power, Nat.not_lt.mpr hle]
  rw [hp] at hx
  rw [gap, hp, show triangle m - 1 - triangle (m-k) = precision m k - 1 by
      unfold precision; omega, Nat.sub_add_cancel (show 1 ≤ precision m k by unfold precision; omega)] at hg
  exact ⟨xs,ys,hm,hx,hy,hg⟩

/-- Padded positive and negative coefficients for the seven finite examples.
The representation (r,b) means b copies of 2^r. The examples have exactly
the stated size, and the root calculation is checked by direct evaluation. -/
private def fixedPair : Nat → List (Nat × Nat) × List (Nat × Nat)
  | 1 =>
    ([(0,31),(1,69055920),(2,123551744),(4,10645152),(6,20831),(8,1)],
     [(0,134217759),(1,2995632),(3,65346048),(5,713988),(7,252)])
  | 2 =>
    ([(0,31),(1,127564357),(2,48316416),(3,18650624),(5,8722164),(7,20086),(9,1)],
     [(0,134217759),(1,27949637),(4,40451808),(6,654226),(8,249)])
  | 3 =>
    ([(0,31),(1,140584306),(2,37961728),(3,11316736),(5,13372632),(7,38244),(9,2)],
     [(0,134217759),(1,24192370),(4,43699872),(6,1163188),(8,490)])
  | 4 =>
    ([(0,31),(1,147421972),(2,31211520),(3,8522240),(5,16048752),(7,69160),(9,4)],
     [(0,134217759),(1,22641428),(4,44581824),(6,1831720),(8,948)])
  | 5 =>
    ([(0,31),(1,150856696),(2,27443200),(3,7429120),(5,17432544),(7,112080),(9,8)],
     [(0,134217759),(1,21881848),(4,44882304),(6,2290000),(8,1768)])
  | 6 =>
    ([(0,31),(1,152567872),(2,25460736),(3,6969344),(5,18131904),(7,143776),(9,16)],
     [(0,134217759),(1,21495872),(4,45005568),(6,2551456),(8,3024)])
  | 7 =>
    ([(0,31),(1,153420496),(2,24444928),(3,6762496),(5,18483072),(7,162624),(9,32)],
     [(0,134217759),(1,21299920),(4,45061632),(6,2690368),(8,4000)])
  | _ => ([],[])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem fixed_check (k : Fin 7) :
    let j := k.val+1
    let (xs,ys) := fixedPair j
    moment xs 0 = 203273679 ∧ moment ys 0 = 203273679 ∧
    ones xs = 31 ∧ ones ys = 134217759 ∧
    (∀ i : Fin 8, i.val ≠ j → moment xs i.val = moment ys i.val) ∧
    moment xs j % 2^(precision 7 j-1) = moment ys j % 2^(precision 7 j-1) ∧
    moment xs j % 2^precision 7 j ≠ moment ys j % 2^precision 7 j := by
  revert k
  decide +kernel

theorem sharp_seven {k : Nat} (hk : 1 ≤ k) (hle : k ≤ 7) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = 203273679 ∧ moment ys 0 = 203273679 ∧
      ones xs = 31 ∧ ones ys = 134217759 ∧
      (∀ i, i ≤ 7 → i ≠ k → moment xs i = moment ys i) ∧
      moment xs k % 2^(precision 7 k-1) = moment ys k % 2^(precision 7 k-1) ∧
      moment xs k % 2^precision 7 k ≠ moment ys k % 2^precision 7 k := by
  have hh := fixed_check ⟨k-1, by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hk] at hh
  obtain ⟨hl,hr,hx,hy,hm,he,hn⟩ := hh
  exact ⟨(fixedPair k).1, (fixedPair k).2, hl,hr,hx,hy,
    fun i hi hne => hm ⟨i,by omega⟩ hne, he,hn⟩

#print axioms sharp_precision
#print axioms sharp_seven
end PowerMoments
