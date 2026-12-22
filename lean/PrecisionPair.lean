import PrecisionBounds

/-!
# A common size for binary precision witnesses

Fix the maximum target precision H. A failed test at any h ≤ H retains
only orders below H, even when the available orders have no prescribed
upper bound. Rounding once at the scale for H gives a common input for
every such failure.
-/

namespace PrecisionPair
open PowerMoments PowerSamples PrecisionProducts

private def loss (is : List Nat) (i : Nat) := (is.map (fun j => j-i)).sum

private theorem discarded (m : Nat) (b : Nat → Nat) (h : Nat) (hf : ¬enough m b h) :
    ∃ p : Nat → Bool, let is := (orders m).filter p
                      is.sum < h ∧
                      ∀ i, 1 ≤ i → i ≤ m → i ∉ is → b i + loss is i < h := by
  induction m generalizing b h with
  | zero =>
    rw [enough] at hf
    exact ⟨fun _ => false, by change 0 < h; omega, fun i hi hu => by omega⟩
  | succ m ih =>
    rw [enough] at hf
    have gate (p : Nat → Bool) (a : Bool) :
        (orders m).filter (fun i => if i = m+1 then a else p i) = (orders m).filter p := by
      apply List.filter_congr
      intro i hi
      rw [if_neg (by have := mem_order.mp hi; omega)]
    split at hf
    · obtain ⟨p,hs,hb⟩ := ih _ _ hf
      refine ⟨fun i => if i = m+1 then true else p i, ?_⟩
      dsimp only
      rw [orders,List.filter_cons,if_pos rfl,if_pos rfl,gate]
      refine ⟨by rw [List.sum_cons]; omega, ?_⟩
      intro i hi hu hn
      simp only [List.mem_cons,not_or] at hn
      have hc := hb i hi (by omega) hn.2
      simp only [loss,List.map_cons,List.sum_cons] at hc ⊢
      omega
    · rename_i hlow
      obtain ⟨p,hs,hb⟩ := ih _ _ hf
      refine ⟨fun i => if i = m+1 then false else p i, ?_⟩
      dsimp only
      rw [orders,List.filter_cons,if_pos rfl,if_neg (by decide),gate]
      refine ⟨hs, ?_⟩
      intro i hi hu hn
      by_cases he : i = m+1
      · have hz (js : List Nat) (hj : ∀ j ∈ js, j ≤ i) : loss js i = 0 := by
          induction js with
          | nil => rfl
          | cons j js ih =>
            have hav := hj j (by simp)
            have ht := ih (fun u h => hj u (by simp [h]))
            simp [loss] at ht ⊢
            omega
        rw [hz _ (by
          intro j hj
          have := mem_order.mp (List.mem_filter.mp hj).1
          omega)]
        rw [he]; omega
      · exact hb i hi (by omega) hn

private theorem loss_gain (is : List Nat) (i : Nat) :
    loss is i + gain is i = is.sum := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    simp only [loss,gain,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem extend (m k : Nat) (p : Nat → Bool) (hle : m ≤ k) :
    (orders k).filter (fun i => decide (i ≤ m) && p i) = (orders m).filter p := by
  induction k with
  | zero =>
    rw [show m = 0 by omega]
    rfl
  | succ k ih =>
    by_cases h : m = k+1
    · rw [h]
      apply List.filter_congr
      intro i hi
      have := (mem_order.mp hi).2
      simp [this]
    · rw [orders,List.filter_cons]
      simp only [show ¬k+1 ≤ m by omega, decide_false, Bool.false_and, Bool.false_eq_true,
        if_false]
      exact ih (by omega)

private theorem scale (is : List Nat) (xs ys : Data) (h i b : Nat)
    (hs : is.sum < h) (ha : Agree is xs ys i) (hb : i ∉ is → b + loss is i < h) :
    moment (copies (2^(h-1-is.sum)) xs) i % 2^b =
      moment (copies (2^(h-1-is.sum)) ys) i % 2^b := by
  rw [moment_copies,moment_copies]
  unfold Agree at ha
  split at ha
  · rw [ha]
  · rename_i hn
    have := hb hn
    have hl := loss_gain is i
    have hd := divides (show b ≤ h-1-is.sum + gain is i by omega)
    rw [← Int.ofNat_inj,Int.natCast_emod,Int.natCast_emod,Int.natCast_pow,
      Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,
      Int.natCast_mul,Int.natCast_mul,Int.natCast_pow,← Int.mul_sub]
    apply Int.dvd_trans hd
    rw [Int.pow_add]
    exact Int.mul_dvd_mul (Int.dvd_refl _) ha

/-- A retained order cannot exceed the sum of the retained orders.
Thus a single list of orders suffices even when m is arbitrary. -/
private theorem realize (m k : Nat) (p : Nat → Bool)
    (hs : ((orders m).filter p).sum ≤ k) :
    ∃ q : Nat → Bool, (orders k).filter q = (orders m).filter p := by
  induction m with
  | zero => exact ⟨_,extend 0 k p (Nat.zero_le k)⟩
  | succ m ih =>
    by_cases hl : m+1 ≤ k
    · exact ⟨_,extend (m+1) k p hl⟩
    rw [orders,List.filter_cons] at hs ⊢
    split at hs
    · rw [List.sum_cons] at hs
      omega
    · next he =>
      rw [if_neg he]
      exact ih hs

/-- The same input works simultaneously for all numbers of available
orders, all targets h ≤ H, and all failed precision vectors. -/
theorem uniform (H t N : Nat) (hn : t + 12*2^(H-1) ≤ N) :
    ∃ F : List (Nat × Nat), moment F 0 = N ∧ ones F = t ∧
      ∀ m h : Nat, h ≤ H → ∀ b : Nat → Nat, ¬PowerSamples.enough m b h →
        ∃ ys : List (Nat × Nat),
          moment ys 0 = N ∧ ones ys = t + 9*2^(h-1) ∧
          ∀ i, 1 ≤ i → i ≤ m → moment F i % 2^(b i) = moment ys i % 2^(b i) := by
  let k := max 6 (H-1)
  obtain ⟨d,B,A,hd,hz,hs,hm,hc⟩ := PrecisionBounds.bounds k (by unfold k; omega)
  obtain ⟨F,hF,h0,hp⟩ := PrecisionPadding.pad B d (2^(H-1)) (k+5) t N hd hz hs hm hn
  refine ⟨F,hF,h0,?_⟩
  intro m h hh b hf
  obtain ⟨p,hsize,hb⟩ := discarded m b h hf
  let is := (orders m).filter p
  obtain ⟨q,hq⟩ := realize m k p (by unfold k; omega)
  specialize hc q
  dsimp only at hc
  rw [hq] at hc
  obtain ⟨xs,ys,hx,hy,he,hxs,_,hw,ha⟩ := hc
  let v := 2^(h-1-is.sum)
  have hv : v*2^is.sum = 2^(h-1) := by
    dsimp only [v,is]
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have hw' (j : Nat) :
      PrecisionPadding.weight (copies v xs) j * d ≤ PrecisionPadding.weight B j * 2^(H-1) := by
    have scale_le : (2:Nat)^(h-1) ≤ 2^(H-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ scale_le)
    rw [PrecisionPadding.weight_copies, Nat.mul_assoc, ← hv,
      Nat.mul_left_comm (PrecisionPadding.weight B j) v]
    exact Nat.mul_le_mul_left v (hw j).1
  obtain ⟨pad,hpad,hp'⟩ := hp (copies v xs) (PrecisionPadding.supported_copies _ hxs)
    (by simp [hx]) hw'
  refine ⟨copies v ys ++ pad,?_,?_,?_⟩
  · rw [moment_append,moment_copies,← he,← moment_copies,← hp',hF]
  · rw [ones_append,ones_copies,hy,hpad,← hv]
    unfold is
    ac_rfl
  · intro i hi hi'
    have heq := scale is xs ys h i (b i) hsize (ha i hi) (hb i hi hi')
    rw [hp',moment_append,Nat.add_mod,heq,← Nat.add_mod]

/-- A single input works for all failing precision vectors. -/
theorem common (m h t N : Nat) (hn : t + 12*2^(h-1) ≤ N) :
    ∃ F : List (Nat × Nat), moment F 0 = N ∧ ones F = t ∧
      ∀ b : Nat → Nat, ¬PowerSamples.enough m b h →
        ∃ ys : List (Nat × Nat),
          moment ys 0 = N ∧ ones ys = t + 9*2^(h-1) ∧
          ∀ i, 1 ≤ i → i ≤ m → moment F i % 2^(b i) = moment ys i % 2^(b i) := by
  obtain ⟨F,hF,h0,hp⟩ := uniform h t N hn
  exact ⟨F,hF,h0,hp m h (Nat.le_refl h)⟩

theorem general (m : Nat) (b : Nat → Nat) (h t N : Nat)
    (hf : ¬PowerSamples.enough m b h) (hn : t + 12*2^(h-1) ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys = t + 9*2^(h-1) ∧
      ∀ i, 1 ≤ i → i ≤ m → moment xs i % 2^(b i) = moment ys i % 2^(b i) := by
  obtain ⟨F,hF,h0,hp⟩ := common m h t N hn
  obtain ⟨ys,hy,hy0,hm⟩ := hp b hf
  exact ⟨F,ys,hF,hy,h0,hy0,hm⟩

#print axioms uniform
#print axioms common
#print axioms general
end PrecisionPair
