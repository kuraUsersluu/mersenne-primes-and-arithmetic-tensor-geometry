import PowerSamples

/-!
# Minimum total precision

At each step the largest available order either settles the residual
target or reduces it by that order. If w larger orders were used, each
positive precision at order i must include w*i digits to account for
their effect in the descending test.
-/

namespace PrecisionMinimum
open PowerMoments PowerSamples

def cost : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, b => cost m b + b (m+1)

def minimum : Nat → Nat → Nat
  | 0, h => h
  | m+1, h => h + minimum m (h-(m+1)) + (h-(m+1))

theorem cost_mono {m : Nat} {b c : Nat → Nat}
    (he : ∀ i, 1 ≤ i → i ≤ m → b i ≤ c i) : cost m b ≤ cost m c := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [cost,cost]
    exact Nat.add_le_add (ih (fun i hi hu => he i hi (by omega))) (he _ (by omega) (by omega))

theorem cost_congr {m : Nat} {b c : Nat → Nat}
    (he : ∀ i, 1 ≤ i → i ≤ m → b i = c i) : cost m b = cost m c :=
  Nat.le_antisymm (cost_mono (fun i hi hu => Nat.le_of_eq (he i hi hu)))
    (cost_mono (fun i hi hu => Nat.le_of_eq (he i hi hu).symm))

theorem enough_congr {m h : Nat} {b c : Nat → Nat}
    (he : ∀ i, 1 ≤ i → i ≤ m → b i = c i) :
    enough m b h ↔ enough m c h := by
  induction m generalizing b c h with
  | zero => rfl
  | succ m ih =>
    rw [enough, enough, he (m+1) (by omega) (by omega)]
    split
    · exact ih (fun i hi hu => congrArg (fun x => x-i) (he i hi (by omega)))
    · exact ih (fun i hi hu => he i hi (by omega))

theorem feasible {m h : Nat} {b : Nat → Nat} (he : enough m b h) : h ≤ triangle m := by
  induction m generalizing b h with
  | zero => rw [enough] at he; omega
  | succ m ih =>
    rw [enough] at he
    rw [triangle]
    split at he <;> have := ih he <;> omega

@[simp] theorem minimum_zero (m : Nat) : minimum m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [minimum,ih]

theorem minimum_small {m h : Nat} (hh : h ≤ m) : minimum m h = h := by
  cases m with
  | zero => rfl
  | succ m => simp [minimum, Nat.sub_eq_zero_of_le hh]

theorem minimum_mono (m : Nat) {h k : Nat} (hh : h ≤ k) :
    minimum m h ≤ minimum m k := by
  induction m generalizing h k with
  | zero => exact hh
  | succ m ih =>
    rw [minimum,minimum]
    have := ih (Nat.sub_le_sub_right hh (m+1))
    omega

/-- Adding an available order cannot raise the minimum when the target
was already feasible. -/
theorem minimum_anti (m h : Nat) (ht : h ≤ triangle m) :
    minimum (m+1) h ≤ minimum m h := by
  induction m generalizing h with
  | zero =>
    rw [triangle] at ht
    have hh : h = 0 := by omega
    simp [hh]
  | succ m ih =>
    rw [triangle] at ht
    change h + minimum (m+1) (h-(m+2)) + (h-(m+2)) ≤
      h + minimum m (h-(m+1)) + (h-(m+1))
    have := Nat.le_trans (ih (h-(m+2)) (by omega))
      (minimum_mono m (show h-(m+2) ≤ h-(m+1) by omega))
    omega

private def charge (w : Nat) (b : Nat → Nat) (i : Nat) :=
  if b i = 0 then 0 else b i + w*i

private theorem shifted (m w : Nat) (b : Nat → Nat) :
    cost m (charge (w+1) (fun i => b i-i)) ≤ cost m (charge w b) := by
  apply cost_mono
  intro i _ _
  simp only [charge, Nat.succ_mul]
  split <;> split <;> omega

private theorem step (m h w : Nat) (hh : m+1 ≤ h) :
    w*h + minimum (m+1) h =
      ((w+1)*(h-(m+1)) + minimum m (h-(m+1))) + (h + w*(m+1)) := by
  have hs : w*(h-(m+1)+(m+1)) = w*h := by rw [Nat.sub_add_cancel hh]
  rw [Nat.mul_add] at hs
  rw [minimum,Nat.succ_mul]
  omega

private theorem lower_aux (m h w : Nat) (b : Nat → Nat) (he : enough m b h) :
    w*h + minimum m h ≤ cost m (charge w b) := by
  induction m generalizing h w b with
  | zero =>
    rw [enough] at he
    simp [he,cost]
  | succ m ih =>
    rw [cost]
    by_cases hz : h = 0
    · simp [hz]
    rw [enough] at he
    split at he
    · next hb =>
      have hc : charge w b (m+1) = b (m+1) + w*(m+1) := if_neg (by omega)
      rw [hc]
      by_cases hh : m+1 ≤ h
      · rw [step m h w hh]
        exact Nat.add_le_add (Nat.le_trans (ih _ (w+1) _ he) (shifted m w b)) (by omega)
      · rw [minimum_small (by omega)]
        have := Nat.mul_le_mul_left w (show h ≤ m+1 by omega)
        omega
    · have := ih _ w _ he
      have := minimum_anti m h (feasible he)
      omega

theorem lower {m h : Nat} {b : Nat → Nat} (he : enough m b h) :
    minimum m h ≤ cost m b := by
  have h0 : charge 0 b = b := by funext i; simp [charge]; omega
  simpa only [h0, Nat.zero_mul, Nat.zero_add] using lower_aux m h 0 b he

/-- Use the largest available orders while the residual target
exceeds the next order. Finish with the order equal to the residual. -/
def allocation : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m+1, h, i =>
    if h ≤ m then
      if i = m+1 then 0 else allocation m h i
    else if i = m+1 then h
    else if allocation m (h-(m+1)) i = 0 then 0
    else allocation m (h-(m+1)) i + i

private theorem allocation_aux (m h w : Nat) (ht : h ≤ triangle m) :
    enough m (allocation m h) h ∧ cost m (charge w (allocation m h)) = w*h + minimum m h := by
  induction m generalizing h w with
  | zero =>
    rw [triangle] at ht
    have hh : h = 0 := by omega
    simp [hh,cost,enough_zero]
  | succ m ih =>
    rw [triangle] at ht
    by_cases hs : h ≤ m
    · obtain ⟨he,hc⟩ := ih h w (by
        have hmt : m ≤ triangle m := by
          cases m with
          | zero => exact Nat.zero_le _
          | succ n => rw [triangle]; omega
        omega)
      have ha : allocation (m+1) h (m+1) = 0 := by rw [allocation, if_pos hs, if_pos rfl]
      have hb (i : Nat) (_ : 1 ≤ i) (hu : i ≤ m) :
          allocation (m+1) h i = allocation m h i := by
        rw [allocation, if_pos hs, if_neg (by omega)]
      constructor
      · by_cases hz : h = 0
        · exact hz.symm ▸ enough_zero _ _
        rw [enough,ha,if_neg (by omega)]
        exact (enough_congr hb).mpr he
      · have hc' : cost m (charge w (allocation (m+1) h)) = cost m (charge w (allocation m h)) :=
          cost_congr (fun i hi hu => by simp only [charge,hb i hi hu])
        have hz : charge w (allocation (m+1) h) (m+1) = 0 := if_pos ha
        rw [cost,hc',hz,hc, minimum_small hs, minimum_small (by omega), Nat.add_zero]
    · obtain ⟨he,hc⟩ := ih (h-(m+1)) (w+1) (by omega)
      have ha : allocation (m+1) h (m+1) = h := by rw [allocation, if_neg hs, if_pos rfl]
      have hb (i : Nat) (_ : 1 ≤ i) (hu : i ≤ m) :
          allocation (m+1) h i - i = allocation m (h-(m+1)) i := by
        rw [allocation, if_neg hs, if_neg (by omega)]
        split <;> omega
      constructor
      · rw [enough,ha,if_pos (Nat.le_refl _)]
        exact (enough_congr hb).mpr he
      · have hc' : cost m (charge w (allocation (m+1) h)) =
            cost m (charge (w+1) (allocation m (h-(m+1)))) := by
          apply cost_congr
          intro i hi hu
          simp only [charge, Nat.succ_mul]
          rw [allocation, if_neg hs, if_neg (show i ≠ m+1 by omega)]
          by_cases hz : allocation m (h-(m+1)) i = 0
          · simp [hz]
          · simp only [if_neg hz, if_neg (show allocation m (h-(m+1)) i + i ≠ 0 by omega)]
            omega
        have hz : charge w (allocation (m+1) h) (m+1) = h + w*(m+1) := by
          simp only [charge, ha, if_neg (show h ≠ 0 by omega)]
        rw [cost, hc', hz, hc, step m h w (by omega)]

theorem optimal {m h : Nat} (ht : h ≤ triangle m) :
    enough m (allocation m h) h ∧ cost m (allocation m h) = minimum m h := by
  have h0 : charge 0 (allocation m h) = allocation m h := by funext i; simp [charge]; omega
  simpa only [h0, Nat.zero_mul, Nat.zero_add] using allocation_aux m h 0 ht

theorem attained {m h : Nat} (ht : h ≤ triangle m) :
    ∃ b : Nat → Nat, enough m b h ∧ cost m b = minimum m h :=
  ⟨allocation m h, optimal ht⟩

private theorem triangle_mono {a b : Nat} (hab : a ≤ b) : triangle a ≤ triangle b := by
  induction b with
  | zero => exact (show a = 0 by omega) ▸ Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · exact he.symm ▸ Nat.le_refl _
    have := ih (by omega)
    change triangle a ≤ b+1 + triangle b
    omega

/-- Twice the sum of all residual targets, plus the initial target.
The last residual vanishes whenever h is attainable. -/
theorem formula (m h : Nat) :
    minimum m h = h + 2*((List.range m).map
      (fun r => h - (triangle m - triangle (m-(r+1))))).sum := by
  induction m generalizing h with
  | zero => simp [minimum]
  | succ m ih =>
    rw [minimum, ih, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have hr (r : Nat) : h - (triangle (m+1) - triangle (m+1-(r.succ+1))) =
        h-(m+1) - (triangle m - triangle (m-(r+1))) := by
      rw [triangle, Nat.succ_sub_succ]
      have := triangle_mono (Nat.sub_le m (r+1))
      omega
    simp only [Function.comp_def, hr, Nat.add_sub_cancel]
    rw [triangle]
    omega

private theorem cost_at {m : Nat} {b c : Nat → Nat}
    (hle : ∀ i, 1 ≤ i → i ≤ m → b i ≤ c i) (he : cost m b = cost m c)
    (i : Nat) (hi : 1 ≤ i) (hu : i ≤ m) : b i = c i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hl (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ m) := hle j hj (by omega)
    have hm := cost_mono hl
    have hn := hle (m+1) (by omega) (by omega)
    rw [cost,cost] at he
    by_cases hs : i = m+1
    · rw [hs]; omega
    · exact ih hl (by omega) (by omega)

private theorem charge_zero {m w : Nat} {b : Nat → Nat} (hc : cost m (charge w b) = 0)
    (i : Nat) (hi : 1 ≤ i) (hu : i ≤ m) : b i = 0 := by
  have hz : cost m (fun _ => 0) = 0 := by
    clear hc hu
    induction m with
    | zero => rfl
    | succ m ih => rw [cost, ih]
  have he := cost_at (fun _ _ _ => Nat.zero_le _) (hz.trans hc.symm) i hi hu
  unfold charge at he
  split at he <;> omega

private theorem minimum_strict (m h : Nat) (ht : h ≤ triangle m) (hh : m < h) :
    minimum (m+1) h < minimum m h := by
  cases m with
  | zero => rw [triangle] at ht; omega
  | succ m =>
    rw [triangle] at ht
    change h + minimum (m+1) (h-(m+2)) + (h-(m+2)) <
      h + minimum m (h-(m+1)) + (h-(m+1))
    have := Nat.le_trans (minimum_anti m (h-(m+2)) (by omega))
      (minimum_mono m (show h-(m+2) ≤ h-(m+1) by omega))
    omega

/-- Once a larger order has been selected, reading an order strictly
larger than the residual target would add an unnecessary charge. -/
private theorem unique_aux (m h w : Nat) (b : Nat → Nat) (he : enough m b h)
    (hc : cost m (charge w b) = w*h + minimum m h) (hw : 0 < w ∨ m ≤ h) :
    ∀ i, 1 ≤ i → i ≤ m → b i = allocation m h i := by
  induction m generalizing h w b with
  | zero => intro i hi hu; omega
  | succ m ih =>
    intro i hi hu
    by_cases hz : h = 0
    · subst h
      have ha := (allocation_aux (m+1) 0 w (Nat.zero_le _)).2
      simp only [minimum_zero,Nat.mul_zero,Nat.add_zero] at hc ha
      exact (charge_zero hc i hi hu).trans (charge_zero ha i hi hu).symm
    rw [cost] at hc
    rw [enough] at he
    split at he
    · next hb =>
      have hs : m+1 ≤ h := by
        apply Decidable.byContradiction
        intro hlt
        have hl : w*h < w*(m+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [minimum_small (by omega), show charge w b (m+1) = b (m+1) + w*(m+1)
          from if_neg (by omega)] at hc
        omega
      rw [step m h w hs, show charge w b (m+1) = b (m+1) + w*(m+1) from if_neg (by omega)] at hc
      have hl := lower_aux m _ (w+1) _ he
      have hd := shifted m w b
      rw [allocation, if_neg (show ¬h ≤ m by omega)]
      by_cases hi' : i = m+1
      · rw [if_pos hi', hi']; omega
      rw [if_neg hi']
      have hu' : i ≤ m := by omega
      have heq := ih _ (w+1) _ he (by omega) (by omega) i hi hu'
      have ha := cost_at (m:=m) (b:=charge (w+1) (fun j => b j-j)) (c:=charge w b)
        (fun j _ _ => by simp only [charge,Nat.succ_mul]; split <;> split <;> omega)
        (by omega) i hi hu'
      by_cases hv : allocation m (h-(m+1)) i = 0
      · rw [if_pos hv]
        have hj : b i - i = 0 := heq.trans hv
        have hz' : charge (w+1) (fun j => b j-j) i = 0 := if_pos hj
        rw [hz', charge] at ha
        split at ha <;> omega
      · rw [if_neg hv]
        omega
    · have hs : h ≤ m := by
        apply Decidable.byContradiction
        intro hlt
        have hl := lower_aux m h w b he
        have := minimum_strict m h (feasible he) (by omega)
        omega
      have hl := lower_aux m h w b he
      rw [minimum_small hs] at hl
      rw [minimum_small (by omega)] at hc
      rw [allocation, if_pos hs]
      by_cases hi' : i = m+1
      · rw [if_pos hi', hi']
        have ha : charge w b (m+1) = 0 := by omega
        unfold charge at ha
        split at ha <;> omega
      rw [if_neg hi']
      exact ih h w b he (by rw [minimum_small hs]; omega) (by omega) i hi (by omega)

/-- A target at least as large as the largest available order has a
unique minimizer on orders 1 through m. -/
theorem unique {m h : Nat} {b : Nat → Nat} (hh : m ≤ h) (he : enough m b h)
    (hc : cost m b = minimum m h) :
    ∀ i, 1 ≤ i → i ≤ m → b i = allocation m h i := by
  have h0 : charge 0 b = b := by funext i; simp [charge]; omega
  exact unique_aux m h 0 b he (by simp [h0,hc]) (Or.inr hh)

#print axioms lower
#print axioms optimal
#print axioms attained
#print axioms formula
#print axioms unique

end PrecisionMinimum
