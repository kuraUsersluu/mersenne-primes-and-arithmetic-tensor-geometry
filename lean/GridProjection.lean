import GridModel
import GridPairing

/-!
# Restricting all probes to the selected singletons and pairs

For each position, allow no change from the all-zero target, or
set one member to a nonzero class. The same substitution is used in
all responses of a polynomial. On this family we count the occupied
coordinates in the block and read each response as a sum of local atoms.
-/

namespace GridBlock

open GridDegree
variable {U I : Finset ℕ} {L u : ℕ → ℕ}

/-- Left and right are equal for a singleton. Its right side is then empty. -/
private def position (I : Finset ℕ) (L : ℕ → ℕ) (l r : ℕ) : Position :=
  ⟨L l, if r = l then 0 else L r, decide (r ∈ I)⟩

private def put (l r : ℕ) (x : ℕ → ℕ) : State → (ℕ → ℕ)
  | .zero => x
  | .left t => Function.update x l (t+1)
  | .right t => Function.update x r (t+1)

private structure Projection (U I : Finset ℕ) (L : ℕ → ℕ) (ps : List Position)
    (x : List State → ℕ → ℕ) : Prop where
  legal : ∀ xs, valid ps xs → Legal U L (x xs)
  count : ∀ xs, valid ps xs → occupied I (x xs) = nonzeroCount ps xs
  query : ∀ u, Probe U L u → ∀ b : ℚ, ∃ f, Query ps f ∧
    ∀ xs, valid ps xs → answers U u (x xs) + b = f xs

private theorem empty (U I : Finset ℕ) (L : ℕ → ℕ) :
    Projection U I L [] (fun _ _ => 0) where
  legal _ _ _ _ := Nat.zero_le _
  count xs _ := by cases xs <;> simp [occupied, nonzeroCount]
  query _ _ b := ⟨_, Query.base b, fun _ _ => by simp [answers]⟩

private theorem right_valid {l r t : ℕ} (h : allowed (position I L l r) (.right t)) :
    t < L r := by
  change t < (if r = l then 0 else L r) at h
  split at h <;> omega

variable {ps : List Position} {x : List State → ℕ → ℕ}

private theorem extend (h : Projection U I L ps x) {l r : ℕ}
    (hl : l ∈ I) (hlU : l ∈ U) (hrU : r ∈ U)
    (hl0 : ∀ xs, valid ps xs → x xs l = 0) (hr0 : ∀ xs, valid ps xs → x xs r = 0) :
    Projection U I L (position I L l r :: ps)
      (fun xs => put l r (x xs.tail) (xs.headD .zero)) where
  legal xs hv := by
    cases xs with
    | nil => contradiction
    | cons s xs =>
      obtain ⟨hs,hv⟩ := hv
      cases s with
      | zero => exact h.legal xs hv
      | left _ => exact legal_update (h.legal xs hv) hs
      | right _ => exact legal_update (h.legal xs hv) (right_valid hs)
  count xs hv := by
    cases xs with
    | nil => contradiction
    | cons s xs =>
      obtain ⟨_,hv⟩ := hv
      cases s with
      | zero => simpa [put, nonzeroCount, contribution] using h.count xs hv
      | left t =>
        change occupied I (Function.update (x xs) l (t+1)) = 1 + nonzeroCount ps xs
        rw [occupied_update t (hl0 xs hv), if_pos hl, h.count xs hv]
      | right t =>
        change occupied I (Function.update (x xs) r (t+1)) =
          (if decide (r ∈ I) then 1 else 0) + nonzeroCount ps xs
        rw [occupied_update t (hr0 xs hv), h.count xs hv]
        simp
  query u hu b := by
    obtain ⟨f,hf,eq⟩ := h.query u hu b
    have hr : (position I L l r).R = 0 ∨ u r < (position I L l r).R := by
      by_cases he : r = l
      · exact Or.inl (if_pos he)
      · exact Or.inr (by simpa only [position, if_neg he] using hu r hrU)
    refine ⟨_, Query.extend (p := position I L l r) (i := u l) (hu l hlU) hr hf, ?_⟩
    intro xs hv
    cases xs with
    | nil => contradiction
    | cons s xs =>
      obtain ⟨_,hv⟩ := hv
      change answers U u (put l r (x xs) s) + b = atom (u l) (u r) s + f xs
      rw [← eq xs hv]
      cases s with
      | zero => simp [atom, put]
      | left t => rw [put, answers_update u t hlU (hl0 xs hv), add_assoc, atom]
      | right t => rw [put, answers_update u t hrU (hr0 xs hv), add_assoc, atom]

private theorem restrict (h : Projection U I L ps x)
    {d : ℕ} {f : (ℕ → ℕ) → ℚ} (hf : Degree U L d f) :
    ∃ g, GridDegree.Degree ps d g ∧ ∀ xs, valid ps xs → g xs = f (x xs) := by
  induction hf with
  | const a => exact ⟨_, .const a, fun _ _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨_, .add ha hb, fun xs hx => congrArg₂ (· + ·) (ea xs hx) (eb xs hx)⟩
  | step hu c _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := h.query _ hu c
    exact ⟨_, .step hb ha, fun xs hx => congrArg₂ (· * ·) (eb xs hx).symm (ea xs hx)⟩


private theorem family (hI : I ⊆ U) (hL : ∀ i ∈ U, 0 < L i)
    {j k : ℕ} {e : ℕ → ℕ}
    (he : ∀ a, a < j+k → e a ∈ U)
    (hi : ∀ a b, a < j+k → b < j+k → e a = e b → a = b)
    (hl : ∀ a, a < j → e a ∈ I)
    (hd : ∀ a, a < k → e (j+a) ∈ I → L (e a) ≠ L (e (j+a)))
    (n : ℕ) (hn : n ≤ j) :
    ∃ ps x, Projection U I L ps x ∧ ps.length = n ∧ pairs ps = min n k ∧
      (∀ p ∈ ps, separated p) ∧
      ∀ a, a < j+k → n ≤ a → (a < j ∨ j+n ≤ a) → ∀ xs, valid ps xs → x xs (e a) = 0 := by
  induction n with
  | zero =>
    exact ⟨[], _, empty U I L, rfl, by simp [pairs], by simp, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ps,x,h,hp,hk,hs,hz⟩ := ih (by omega)
    let b := if n < k then j+n else n
    have hb : b < j+k := by unfold b; split <;> omega
    have hn' : n < j := hn
    have hlU := hI (hl n hn')
    have hrU := he b hb
    have hlz := hz n (by omega) le_rfl (Or.inl hn')
    have hrz := hz b hb (by unfold b; split <;> omega) (by unfold b; split <;> omega)
    let p := position I L (e n) (e b)
    have hne : n < k → e b ≠ e n := by
      intro hne eq
      have := hi b n hb (by omega) eq
      unfold b at this
      split at this <;> omega
    refine ⟨p::ps, _, extend h (hl n hn') hlU hrU hlz hrz, by simp [hp], ?_, ?_, ?_⟩
    · rw [pairs, hk]
      by_cases hnk : n < k
      · have hpos : p.R ≠ 0 := by
          simp only [p, position, if_neg (hne hnk)]
          exact (hL _ hrU).ne'
        rw [if_neg hpos]
        omega
      · have heq : e b = e n := by simp [b, hnk]
        have hzero : p.R = 0 := if_pos heq
        rw [if_pos hzero]
        omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · have hpos := (hL _ hlU).ne'
        by_cases hnk : n < k
        · simp only [separated, p, position, decide_eq_true_eq, if_neg (hne hnk)]
          split
          · rename_i mem
            have hbeq : b = j+n := if_pos hnk
            rw [hbeq] at mem ⊢
            exact hd n hnk mem
          · exact hpos
        · have heq : e b = e n := by simp [b, hnk]
          simpa [separated, p, position, heq] using hpos
      · exact hs q hq
    · intro a ha hna hor xs hv
      have hnl : e a ≠ e n := fun eq => by
        have := hi a n ha (by omega) eq
        omega
      have hnr : e a ≠ e b := fun eq => by
        have := hi a b ha hb eq
        unfold b at this
        split at this <;> omega
      cases xs with
      | nil => contradiction
      | cons s xs =>
        obtain ⟨_,hv⟩ := hv
        have heq := hz a ha (by omega) (by omega) xs hv
        change put (e n) (e b) (x xs) s (e a) = 0
        cases s <;> simp only [put, Function.update_of_ne hnl, Function.update_of_ne hnr, heq]

/-- For any k admitting the disjoint arrangement, the original polynomial
on free coordinates restricts to one of the same degree on the test family.
The output at a valid state list counts zero coordinates by subtraction. -/
theorem project (hI : I ⊆ U) (hL : ∀ i ∈ U, 0 < L i)
    {j k M : ℕ} (hj : j ≤ I.card) (hkj : k ≤ j) (hN : j+k ≤ U.card)
    (hM : k+M ≤ U.card) (hm : ∀ v, (I.filter fun i => L i = v).card ≤ M)
    {d : ℕ} {f : (ℕ → ℕ) → ℚ} (hf : Degree U L d f) :
    ∃ (ps : List Position) (x : List State → ℕ → ℕ) (g : List State → ℚ), ps.length = j ∧ pairs ps = k ∧ (∀ p ∈ ps, separated p) ∧
      GridDegree.Degree ps d g ∧
      ∀ xs, valid ps xs → Legal U L (x xs) ∧ g xs = f (x xs) ∧
        hits I (x xs) + nonzeroCount ps xs = I.card := by
  obtain ⟨e,he,hi,hl,hd⟩ := choose U I L j k M hI hj hkj hN hM hm
  obtain ⟨ps,x,h,hp,hk,hs,_⟩ := family hI hL he hi hl hd j le_rfl
  obtain ⟨g,hg,eq⟩ := restrict h hf
  refine ⟨ps,x,g,hp,hk.trans (min_eq_right hkj),hs,hg,fun xs hv =>
    ⟨h.legal xs hv,eq xs hv,?_⟩⟩
  rw [← h.count xs hv, partition]

#print axioms project

end GridBlock
