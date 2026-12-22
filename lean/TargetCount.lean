import ZhouProduct

/-!
Prescribed counts at arbitrary targets. A positive integer L clears the
denominators of all weights. The weight of one piece is w = L/a, where a
is its left endpoint. In the theorem J may be any integer with t ≤ 36*J.
-/
namespace TargetCount
open ProductCount

abbrev Piece := Nat × List Nat

def exponents : List Piece → List Nat
  | [] => []
  | (_,ds) :: ps => ds ++ exponents ps

def G (ds : List Nat) := R (ds.filter Zhou.hit)

def weighted : List Piece → Nat
  | [] => 0
  | (w,ds) :: ps => w * bits (G ds) + weighted ps

def valid (J L : Nat) (ps : List Piece) : Prop :=
  ∀ p ∈ ps, ∀ d ∈ p.2, 4 ≤ d ∧ L ≤ p.1*d ∧ J*(p.1*d) < (J+1)*L

/-- A dyadic interval beginning at A is split into J pieces.
Here (J+r)*A/J is the left endpoint of piece r, with 0 ≤ r < J. -/
theorem piece_bounds {J L w A r d : Nat} (hJ : 0 < J) (hL : 0 < L)
    (ha : 4 ≤ A) (hw : w*((J+r)*A) = J*L)
    (hl : (J+r)*A ≤ J*d) (hu : J*d < (J+r+1)*A) :
    4 ≤ d ∧ L ≤ w*d ∧ J*(w*d) < (J+1)*L := by
  have hlow := Nat.mul_le_mul_right A (Nat.le_add_right J r)
  have hd := Nat.le_of_mul_le_mul_left (Nat.le_trans hlow hl) hJ
  have hwp : 0 < w := by
    by_cases hz : w = 0
    · rw [hz, Nat.zero_mul] at hw
      exact (Nat.ne_of_gt (Nat.mul_pos hJ hL) hw.symm).elim
    omega
  have hwl := Nat.mul_le_mul_left w hl
  rw [hw, Nat.mul_left_comm] at hwl
  have hwa := Nat.mul_le_mul_left w hlow
  rw [hw, Nat.mul_left_comm] at hwa
  have hsmall := Nat.le_of_mul_le_mul_left hwa hJ
  have hwh := Nat.mul_lt_mul_of_pos_left hu hwp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, hw, Nat.mul_left_comm] at hwh
  rw [Nat.add_mul, Nat.one_mul]
  exact ⟨Nat.le_trans ha hd, Nat.le_of_mul_le_mul_left hwl hJ, by omega⟩

private theorem sum_bounds (J L w : Nat) (xs : List Nat)
    (h : ∀ d ∈ xs, L ≤ w*d ∧ J*(w*d) < (J+1)*L) :
    L*xs.length ≤ w*xs.sum ∧ J*(w*xs.sum) ≤ ((J+1)*L-1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    specialize ih (fun i hi => h i (by simp [hi]))
    rw [List.length_cons, List.sum_cons, Nat.mul_succ, Nat.mul_succ, Nat.mul_add, Nat.mul_add]
    omega

theorem bounds {J L : Nat} (ps : List Piece) (h : valid J L ps)
    (hs : (exponents ps).Pairwise (· < ·)) :
    L*((exponents ps).filter Zhou.hit).length ≤ weighted ps ∧
    J*weighted ps ≤ ((J+1)*L-1)*((exponents ps).filter Zhou.hit).length := by
  induction ps with
  | nil => simp [exponents,weighted]
  | cons p ps ih =>
    rcases p with ⟨w,ds⟩
    rw [exponents, List.pairwise_append] at hs
    specialize ih (fun x hx => h x (by simp [hx])) hs.2.1
    have hh : ∀ d ∈ ds, 4 ≤ d ∧ L ≤ w*d ∧ J*(w*d) < (J+1)*L := h (w,ds) (by simp)
    have hl := sum_bounds J L w (ds.filter Zhou.hit)
      (fun d hd => (hh d (List.mem_filter.mp hd).1).2)
    have he : bits (G ds) = (ds.filter Zhou.hit).sum := by
      apply bit_length _ (List.Pairwise.filter _ hs.1)
      intro d hd
      have := (hh d (List.mem_filter.mp hd).1).1
      omega
    rw [weighted, he, exponents, List.filter_append, List.length_append, Nat.mul_add,
      Nat.mul_add J, Nat.mul_add ((J+1)*L-1)]
    omega

private theorem separation {J L t n w : Nat}
    (hL : 0 < L) (ht : 0 < t) (htJ : t ≤ 36*J)
    (hl : L*n ≤ w) (hu : J*w ≤ ((J+1)*L-1)*n) :
    n = t ↔ (t%36=n%36 ∧ L*t ≤ w ∧ J*w < (J+1)*L*t) := by
  have hJ : 0 < J := by omega
  have hJL := Nat.mul_pos hJ hL
  have hlt := Nat.mul_le_mul_left L htJ
  rw [Nat.mul_left_comm] at hlt
  have upper : J*w ≤ (J+1)*L*n :=
    Nat.le_trans hu (Nat.mul_le_mul_right n (Nat.sub_le _ _))
  constructor
  · rintro rfl
    exact ⟨rfl,hl,Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt (Nat.mul_pos (by omega) hL) (by decide)) ht)⟩
  · rintro ⟨hc,ha,hb⟩
    by_cases big : t+36 ≤ n
    · have hh := Nat.mul_le_mul_left (J*L) big
      rw [Nat.mul_add, Nat.mul_comm (J*L) 36] at hh
      have hw := Nat.mul_le_mul_left J hl
      rw [← Nat.mul_assoc] at hw
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hb
      rw [Nat.mul_comm L J] at hlt
      omega
    by_cases small : n+36 ≤ t
    · have hh := Nat.mul_le_mul_left (J*L) small
      rw [Nat.mul_add, Nat.mul_comm (J*L) 36] at hh
      have hw := Nat.mul_le_mul_left J ha
      rw [← Nat.mul_assoc] at hw
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at upper
      rw [Nat.mul_comm L J] at hlt
      have := Nat.mul_lt_mul_of_pos_left (show n < t by omega) hL
      omega
    omega

theorem targets {J L t : Nat} (ps : List Piece) (hL : 0 < L)
    (ht : 0 < t) (htJ : t ≤ 36*J) (h : valid J L ps)
    (hs : (exponents ps).Pairwise (· < ·)) :
    ((exponents ps).filter Zhou.hit).length = t ↔
      (2^t * G (exponents ps)^2)%135 = 2^bits (G (exponents ps))%135 ∧
      L*t ≤ weighted ps ∧ J*weighted ps < (J+1)*L*t := by
  have hh : ∀ d ∈ exponents ps, 4 ≤ d := by
    clear hs
    induction ps with
    | nil => simp [exponents]
    | cons p ps ih =>
      rcases p with ⟨w,ds⟩
      intro d hd
      rw [exponents, List.mem_append] at hd
      rcases hd with hd | hd
      · exact (h (w,ds) (by simp) d hd).1
      · exact ih (fun x hx => h x (by simp [hx])) d hd
  obtain ⟨hl,hu⟩ := bounds ps h hs
  unfold G
  rw [Dyadic.countMod36 _ t (List.Pairwise.filter _ hs) (fun d hd =>
    Dyadic.hit_good (hh d (List.mem_filter.mp hd).1) (List.mem_filter.mp hd).2)]
  exact separation hL ht htJ hl hu

#print axioms piece_bounds
#print axioms bounds
#print axioms targets
end TargetCount
