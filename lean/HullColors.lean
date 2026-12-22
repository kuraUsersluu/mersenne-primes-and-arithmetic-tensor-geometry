import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Pairings of the edges on at least six vertices

A zero edge forces all pairings between the two incident rows to vanish
away from matching columns. The matching pairings then rule out zero edges.
For two equal edges at k, a difference between their opposite rows gives
a linear functional that vanishes on row k except at one column.
-/

namespace BinaryHull

open Finset Module

variable {ι W : Type} [AddCommGroup W] [Module (ZMod 2) W]

private structure ColorRows (b : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (p : ι → ι → W) :
    Prop where
  swap : ∀ x y, b x y = b y x
  symm : ∀ i j, p i j = p j i
  span : ∀ k w, (∀ i, i ≠ k → b w (p k i) = 0) → w = 0
  diff : ∀ i h, i ≠ h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n
  four : ∀ k i m n, k ≠ i → k ≠ m → k ≠ n → i ≠ m → i ≠ n → m ≠ n →
    b (p k i) (p m n) = b (p k m) (p i n)

section Counting

variable [Fintype W] (hw : Fintype.card W = 4)
include hw

private theorem same_in_kernel (f : W →ₗ[ZMod 2] ZMod 2) {x y z : W}
    (hx : x ≠ 0) (hy : y ≠ 0) (fx : f x = 0) (fy : f y = 0) (fz : f z ≠ 0) :
    x = y := by
  classical
  by_contra hxy
  have hz : z ≠ 0 := fun h => fz (by rw [h, map_zero])
  have hzx : z ≠ x := fun h => fz (by rw [h, fx])
  have hzy : z ≠ y := fun h => fz (by rw [h, fy])
  have hall : ({z, x, y, 0} : Finset W) = univ := by
    apply eq_univ_of_card
    rw [hw, card_insert_of_notMem (by simp [hz, hzx, hzy]),
      card_insert_of_notMem (by simp [hx, hxy]),
      card_insert_of_notMem (by simp [hy]), card_singleton]
  have he : z+x ∈ ({z, x, y, 0} : Finset W) := hall.symm ▸ mem_univ _
  simp only [mem_insert, mem_singleton] at he
  have hn : f (z+x) ≠ 0 := by rw [map_add, fx, add_zero]; exact fz
  rcases he with he | he | he | he
  · exact hx (add_left_cancel (he.trans (add_zero z).symm))
  · exact hn (by rw [he, fx])
  · exact hn (by rw [he, fy])
  · exact hn (by rw [he, map_zero])

omit [Module (ZMod 2) W] in
private theorem repeat_color [Fintype ι] (hc : 6 ≤ Fintype.card ι) {k n : ι}
    (hkn : k ≠ n) (f : ι → W) (hn : ∀ i, i ≠ k → i ≠ n → f i ≠ 0) :
    ∃ i h, i ≠ k ∧ h ≠ k ∧ i ≠ n ∧ h ≠ n ∧ i ≠ h ∧ f i = f h := by
  classical
  let S := ((univ : Finset ι).erase k).erase n
  let T := (univ : Finset W).erase 0
  have hcard : T.card < S.card := by
    unfold S T
    rw [card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_erase.mpr ⟨hkn.symm, mem_univ n⟩),
      card_erase_of_mem (mem_univ _), card_univ, card_univ, hw]
    omega
  have hmem (i : ι) : i ∈ S ↔ i ≠ n ∧ i ≠ k := by simp [S]
  have hmap : Set.MapsTo f S T := by
    intro i hi
    obtain ⟨hin, hik⟩ := (hmem i).mp hi
    exact mem_erase.mpr ⟨hn i hik hin, mem_univ _⟩
  obtain ⟨i, hi, h, hh, hih, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  obtain ⟨hin, hik⟩ := (hmem i).mp hi
  obtain ⟨hhn, hhk⟩ := (hmem h).mp hh
  exact ⟨i, h, hik, hhk, hin, hhn, hih, he⟩

end Counting

namespace ColorRows

variable {b : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2} {p : ι → ι → W}
  (H : ColorRows b p) {k i h n : ι}

include H

private theorem difference (hik : i ≠ k) (hhk : h ≠ k) (hih : i ≠ h)
    (he : p k i = p k h) (hni : n ≠ i) (hnh : n ≠ h) (hne : p i n ≠ p h n) :
    n ≠ k ∧ b (p i n - p h n) (p k n) ≠ 0 ∧
      ∀ m, m ≠ k → m ≠ n → b (p i n - p h n) (p k m) = 0 := by
  have hnk : n ≠ k := by
    intro e
    exact hne (by rw [e, H.symm i, H.symm h, he])
  have hai : b (p k i) (p i n) = b (p k i) (p h n) := by
    rw [H.four k i h n hik.symm hhk.symm hnk.symm hih hni.symm hnh.symm, he]
  have hz (m : ι) (hmk : m ≠ k) (hmn : m ≠ n) : b (p i n - p h n) (p k m) = 0 := by
    rw [H.swap, map_sub, sub_eq_zero]
    by_cases hmi : m = i
    · rwa [hmi]
    by_cases hmh : m = h
    · rwa [hmh, ← he]
    rw [← H.four k i m n hik.symm hmk.symm hnk.symm (Ne.symm hmi) hni.symm hmn,
      ← H.four k h m n hhk.symm hmk.symm hnk.symm (Ne.symm hmh) hnh.symm hmn, he]
  refine ⟨hnk, ?_, hz⟩
  intro hzero
  apply sub_ne_zero.mpr hne
  apply H.span k
  intro m hmk
  by_cases hmn : m = n
  · rwa [hmn]
  exact hz m hmk hmn

private theorem paired_at_zero (hik : i ≠ k) (hi : p k i = 0)
    (hnk : n ≠ k) (hni : n ≠ i) (hn : p k n ≠ 0) :
    b (p k n) (p i n) = 1 := by
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (b (p k n) (p i n)) with hz | ho
  · exfalso
    apply hn
    apply H.span i
    intro m hmi
    by_cases hmk : m = k
    · rw [hmk, H.symm i, hi, map_zero]
    by_cases hmn : m = n
    · rwa [hmn]
    rw [← H.four k i n m hik.symm hnk.symm (Ne.symm hmk) hni.symm hmi.symm (Ne.symm hmn),
      hi, map_zero, LinearMap.zero_apply]
  · exact ho

private theorem unique_zero (hik : i ≠ k) (hi : p k i = 0)
    (hhk : h ≠ k) (hhi : h ≠ i) : p k h ≠ 0 := by
  intro hh
  obtain ⟨n, hni, hnh, hne⟩ := H.diff i h hhi.symm
  obtain ⟨hnk, hn, _⟩ := H.difference hik hhk hhi.symm (hi.trans hh.symm) hni hnh hne
  have hp : p k n ≠ 0 := fun hz => hn (by rw [hz, map_zero])
  apply hn
  rw [H.swap, map_sub, H.paired_at_zero hik hi hnk hni hp,
    H.paired_at_zero hhk hh hnk hnh hp, sub_self]

variable [Fintype ι] [Fintype W] (hc : 6 ≤ Fintype.card ι) (hw : Fintype.card W = 4)
include hc hw

private theorem no_zero (hik : i ≠ k) : p k i ≠ 0 := by
  intro hi
  obtain ⟨m, n, hmk, hnk, hmi, hni, hmn, he⟩ :=
    repeat_color hw hc hik.symm (p k) (fun _ hhk hhi => H.unique_zero hik hi hhk hhi)
  have ho := H.paired_at_zero hik hi hnk hni (H.unique_zero hik hi hnk hni)
  rw [← he, ← H.four k i m n hik.symm hmk.symm hnk.symm hmi.symm hni.symm hmn,
    hi, map_zero, LinearMap.zero_apply] at ho
  exact zero_ne_one ho

private theorem impossible : False := by
  obtain ⟨k, t, hkt⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  obtain ⟨i, h, hik, hhk, _, _, hih, he⟩ :=
    repeat_color hw hc hkt (p k) (fun _ hjk _ => H.no_zero hc hw hjk)
  obtain ⟨n, hni, hnh, hne⟩ := H.diff i h hih
  obtain ⟨hnk, hn, hz⟩ := H.difference hik hhk hih he hni hnh hne
  have hrow (u v : ι) (huk : u ≠ k) (hvk : v ≠ k) (hun : u ≠ n) (hvn : v ≠ n) :
      p k u = p k v :=
    same_in_kernel hw (b (p i n - p h n)) (H.no_zero hc hw huk) (H.no_zero hc hw hvk)
      (hz u huk hun) (hz v hvk hvn) hn
  obtain ⟨u, v, huk, hvk, hun, hvn, huv, huv'⟩ :=
    repeat_color hw hc hnk.symm (fun j => p j n) (fun _ _ hjn => H.no_zero hc hw hjn.symm)
  obtain ⟨m, hmu, hmv, hdiff⟩ := H.diff u v huv
  have hmn : m ≠ n := fun e => hdiff (by rwa [e])
  obtain ⟨hmk, hm, hz'⟩ :=
    H.difference huk hvk huv (hrow u v huk hvk hun hvn) hmu hmv hdiff
  apply hm
  rw [hrow m u hmk huk hmn hun]
  exact hz' u huk hmu.symm

end ColorRows

/-- No symmetric array on at least six indices satisfies the row, separation and
four-index conditions in a two-dimensional binary space. The diagonal
entries of the array are unrestricted. -/
theorem colors_impossible_ge [Fintype ι] [FiniteDimensional (ZMod 2) W]
    (hc : 6 ≤ Fintype.card ι) (hd : finrank (ZMod 2) W = 2)
    (b : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (p : ι → ι → W)
    (hb : ∀ x y, b x y = b y x) (hp : ∀ i j, p i j = p j i)
    (hspan : ∀ k w, (∀ i, i ≠ k → b w (p k i) = 0) → w = 0)
    (hdiff : ∀ i h, i ≠ h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n)
    (hfour : ∀ k i m n, k ≠ i → k ≠ m → k ≠ n → i ≠ m → i ≠ n → m ≠ n →
      b (p k i) (p m n) = b (p k m) (p i n)) : False := by
  letI : Finite W := Module.finite_of_finite (ZMod 2)
  letI : Fintype W := Fintype.ofFinite W
  have hw : Fintype.card W = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hd]
    decide
  exact ColorRows.impossible (b := b) (p := p) ⟨hb, hp, hspan, hdiff, hfour⟩ hc hw

/-- The case of six indices. -/
theorem colors_impossible [Fintype ι] [FiniteDimensional (ZMod 2) W]
    (hc : Fintype.card ι = 6) (hd : finrank (ZMod 2) W = 2)
    (b : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (p : ι → ι → W)
    (hb : ∀ x y, b x y = b y x) (hp : ∀ i j, p i j = p j i)
    (hspan : ∀ k w, (∀ i, i ≠ k → b w (p k i) = 0) → w = 0)
    (hdiff : ∀ i h, i ≠ h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n)
    (hfour : ∀ k i m n, k ≠ i → k ≠ m → k ≠ n → i ≠ m → i ≠ n → m ≠ n →
      b (p k i) (p m n) = b (p k m) (p i n)) : False :=
  colors_impossible_ge hc.ge hd b p hb hp hspan hdiff hfour

#print axioms colors_impossible_ge
#print axioms colors_impossible

end BinaryHull
