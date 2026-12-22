import PrecisionBase

/-!
# Multiplicity bounds for all finite sets of orders

At step m the lists of bounds have a common denominator d.
The negative and positive totals, divided by d, are at most
12 - 14/2^m and 14 - 14/2^m, respectively. The next factor
costs at most 14/2^(m+1) in either total.
-/

namespace PrecisionBounds
open PowerMoments PrecisionProducts
open PrecisionPadding hiding Data

private def combine (q : Nat) (a b : Data) := copies q a ++ double b

private theorem combine_size (q : Nat) (a b : Data) :
    moment (combine q a b) 0 = q * moment a 0 + moment b 0 := by
  simp [combine]

private theorem combine_support {a b : Data} {k : Nat} (q : Nat)
    (ha : supported a k) (hb : supported b k) : supported (combine q a b) (k+1) :=
  supported_append (supported_copies q (supported_mono ha (by omega))) (supported_double hb)

private theorem shift {a b x y : Data} {d u : Nat}
    (hx : ∀ j, weight x j * d ≤ weight a j * u)
    (hy : ∀ j, weight y j * d ≤ weight b j * u) (q j : Nat) :
    weight (combine q x y) j * (q*d) ≤ weight (combine q a b) j * (q*u) := by
  have hh : weight (double y) j * d ≤ weight (double b) j * u := by
    cases j with
    | zero => simp
    | succ j => simpa using hy j
  have ht := Nat.add_le_add (Nat.mul_le_mul_left q (hx j)) hh
  have := Nat.mul_le_mul_left q ht
  simp only [combine,weight_append,weight_copies]
  grind

private theorem keep {a b x : Data} {d u : Nat}
    (hx : ∀ j, weight x j * d ≤ weight a j * u) (q j : Nat) :
    weight x j * (q*d) ≤ weight (combine q a b) j * u := by
  simp only [combine,weight_append,weight_copies]
  have := Nat.mul_le_mul_left q (hx j)
  grind

private theorem total {w a d c : Nat} (hw : 0 < w)
    (ha : w*a+14*d ≤ w*c*d) : a ≤ c*d := by
  apply Nat.le_of_mul_le_mul_left _ hw
  rw [← Nat.mul_assoc]
  omega

private theorem update {w a b d c : Nat}
    (ha : w*a+14*d ≤ w*c*d) (hb : b ≤ 14*d) :
    w*2 * (w*2*a + b) + 14*(w*2*d) ≤ w*2*c*(w*2*d) := by
  have h : w*2*a+b+14*d ≤ w*2*c*d := by grind
  have := Nat.mul_le_mul_left (w*2) h
  grind

def Covers (m d : Nat) (B A : Data) : Prop :=
  ∀ p : Nat → Bool, let is := (orders m).filter p
    ∃ xs ys : Data, ones xs = 0 ∧ ones ys = 9 * 2^is.sum ∧
      moment xs 0 = moment ys 0 ∧
      supported xs (m+5) ∧ supported ys (m+5) ∧
      (∀ j, weight xs j * d ≤ weight B j * 2^is.sum ∧
            weight ys j * d ≤ weight A j * 2^is.sum) ∧
      ∀ i, 1 ≤ i → Agree is xs ys i

private theorem extend {m d : Nat} {B A : Data} (h : Covers m d B A) :
    let q := 2^(m+1)
    Covers (m+1) (q*d) (combine q B A) (combine q A B) := by
  intro q p
  obtain ⟨xs,ys,hx,hy,he,hxs,hys,hb,ha⟩ := h p
  have h1 j := (hb j).1
  have h2 j := (hb j).2
  dsimp only
  rw [orders,List.filter_cons]
  split
  · refine ⟨combine q xs ys,combine q ys xs,?_,?_,?_,combine_support _ hxs hys,
        combine_support _ hys hxs,?_,fun i hi => step _ _ _ _ _ (ha i hi)⟩
    · simp [combine,hx]
    · rw [List.sum_cons,Nat.pow_add]
      simp only [combine,ones_append,ones_copies,ones_double,Nat.add_zero,hy]
      unfold q
      ac_rfl
    · simp [combine_size,he]
    · intro j
      rw [List.sum_cons,Nat.pow_add]
      exact ⟨shift h1 h2 q j,shift h2 h1 q j⟩
  · exact ⟨xs,ys,hx,hy,he,supported_mono hxs (by omega),supported_mono hys (by omega),
      fun j => ⟨keep h1 q j,keep h2 q j⟩,ha⟩

private theorem all_bounds (m : Nat) (hl : 6 ≤ m) :
    ∃ (d : Nat) (B A : Data), 0 < d ∧ ones B = 0 ∧
      supported B (m+5) ∧ supported A (m+5) ∧
      2^m * moment B 0 + 14*d ≤ 2^m*12*d ∧
      2^m * moment A 0 + 14*d ≤ 2^m*14*d ∧ Covers m d B A := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hsmall : m < 6
    · rw [show m = 5 by omega]
      exact ⟨2^21, PrecisionBase.neg, PrecisionBase.pos, by decide, by decide,
        by unfold supported; decide, by unfold supported; decide,
        by decide, by decide, PrecisionBase.base⟩
    obtain ⟨d,B,A,hd,hz,hs,ht,hb,ha,h⟩ := ih (by omega)
    have ha' := total (Nat.two_pow_pos m) ha
    have hb' : moment B 0 ≤ 14*d := by have := total (Nat.two_pow_pos m) hb; omega
    let q := 2^(m+1)
    refine ⟨q*d, combine q B A, combine q A B, Nat.mul_pos (Nat.two_pow_pos _) hd,
      by simp [combine,hz],combine_support q hs ht,combine_support q ht hs,?_,?_,extend h⟩
    · rw [combine_size]
      unfold q
      rw [Nat.pow_succ]
      exact update hb ha'
    · rw [combine_size]
      unfold q
      rw [Nat.pow_succ]
      exact update ha hb'

theorem bounds (m : Nat) (hl : 6 ≤ m) :
    ∃ (d : Nat) (B A : Data), 0 < d ∧ ones B = 0 ∧
      supported B (m+5) ∧ moment B 0 ≤ 12*d ∧ Covers m d B A := by
  obtain ⟨d,B,A,hd,hz,hs,_,hb,_,h⟩ := all_bounds m hl
  exact ⟨d,B,A,hd,hz,hs,total (Nat.two_pow_pos m) hb,h⟩

#print axioms bounds
end PrecisionBounds
