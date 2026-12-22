import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Linear maps attached to the vertices of a symmetric array

The entries of the array lie in a binary plane. Maps at its vertices
take values in an arbitrary binary vector space. The diagonal entries
are not used.
-/

namespace BinaryHull

open Finset Module Submodule

local notation "K" => ZMod 2

variable {ι W D : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup D] [Module K D]

private structure PencilRows (p : ι → ι → W) (q : ι → W →ₗ[K] D) : Prop where
  symm : ∀ i j, p i j = p j i
  span : ∀ i, q i = 0 → Submodule.span K {w | ∃ j, j ≠ i ∧ p i j = w} = ⊤
  diff : ∀ i h, i ≠ h → q i = q h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → q i (p j k) = q j (p i k)
  common : ∀ w, (∀ i, q i w = 0) → w = 0

namespace PencilRows

variable {p : ι → ι → W} {q : ι → W →ₗ[K] D}
  (H : PencilRows p q) {i h n : ι}

private theorem same_kernel {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    (hc : Fintype.card V ≤ 4) (f : V →ₗ[K] D) {x y z : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (fx : f x = 0) (fy : f y = 0) (fz : f z ≠ 0) :
    x = y := by
  classical
  by_contra hxy
  have hz : z ≠ 0 := fun h => fz (by rw [h, map_zero])
  have hzx : z ≠ x := fun h => fz (by rw [h, fx])
  have hzy : z ≠ y := fun h => fz (by rw [h, fy])
  have hall : ({z, x, y, 0} : Finset V) = univ := by
    apply eq_univ_of_card
    have hl := card_le_univ ({z, x, y, 0} : Finset V)
    have hc' : ({z, x, y, 0} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [hz, hzx, hzy]),
        card_insert_of_notMem (by simp [hx, hxy]),
        card_insert_of_notMem (by simp [hy]), card_singleton]
    omega
  have he : z + x ∈ ({z, x, y, 0} : Finset V) := hall.symm ▸ mem_univ _
  simp only [mem_insert, mem_singleton] at he
  have hn : f (z + x) ≠ 0 := by rw [map_add, fx, add_zero]; exact fz
  rcases he with he | he | he | he
  · exact hx (add_left_cancel (he.trans (add_zero z).symm))
  · exact hn (by rw [he, fx])
  · exact hn (by rw [he, fy])
  · exact hn (by rw [he, map_zero])

include H

/-- The difference between two rows with equal labels is detected only
by the label of the column where it occurs. -/
private theorem difference (hih : i ≠ h) (he : q i = q h)
    (hni : n ≠ i) (hnh : n ≠ h) (hd : p i n ≠ p h n) :
    q n (p i n - p h n) ≠ 0 ∧ ∀ m, m ≠ n → q m (p i n - p h n) = 0 := by
  have hai : q i (p i n) = q i (p h n) := by
    rw [H.triple i h n hih hni.symm hnh.symm, he]
  have hz (m : ι) (hmn : m ≠ n) : q m (p i n - p h n) = 0 := by
    rw [map_sub, sub_eq_zero]
    by_cases hmi : m = i
    · rwa [hmi]
    by_cases hmh : m = h
    · rwa [hmh, ← he]
    rw [H.triple m i n hmi hmn hni.symm,
      H.triple m h n hmh hmn hnh.symm, he]
  refine ⟨?_, hz⟩
  intro hn
  apply sub_ne_zero.mpr hd
  apply H.common
  intro m
  by_cases hmn : m = n
  · rwa [hmn]
  exact hz m hmn

private theorem paired_at_zero (hi : q i = 0) (hn : q n ≠ 0) :
    q n (p i n) ≠ 0 := by
  intro he
  apply hn
  have hni : n ≠ i := fun e => hn (e ▸ hi)
  have hle : Submodule.span K {w | ∃ j, j ≠ i ∧ p i j = w} ≤ LinearMap.ker (q n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hji, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_cases hjn : j = n
    · rwa [hjn]
    rw [H.triple n i j hni (Ne.symm hjn) hji.symm, hi, LinearMap.zero_apply]
  rw [H.span i hi, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hle

private theorem second_label [FiniteDimensional K W] (hw : finrank K W = 2)
    (hi : q i = 0) (hn : q n ≠ 0) : ∃ m, m ≠ n ∧ q m ≠ 0 := by
  by_contra hnone
  have hp : p i n ≠ 0 := fun e => H.paired_at_zero hi hn (by rw [e, map_zero])
  have hle : Submodule.span K {w | ∃ j, j ≠ i ∧ p i j = w} ≤ K ∙ p i n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hji, rfl⟩
    by_cases hjn : j = n
    · subst j
      exact Submodule.subset_span (Set.mem_singleton _)
    have hz : p i j = 0 := by
      apply H.common
      intro m
      by_cases hmi : m = i
      · rw [hmi, hi, LinearMap.zero_apply]
      by_cases hmj : m = j
      · have hj : q j = 0 := Classical.byContradiction fun he => hnone ⟨j, hjn, he⟩
        rw [hmj, hj, LinearMap.zero_apply]
      rw [H.triple m i j hmi hmj hji.symm, hi, LinearMap.zero_apply]
    rw [hz]
    exact zero_mem _
  rw [H.span i hi] at hle
  have hh := finrank_mono hle
  rw [finrank_top, hw, finrank_span_singleton hp] at hh
  omega

private theorem repeated_nonzero [FiniteDimensional K W] [Fintype W]
    (hw : finrank K W = 2) (hc : Fintype.card W ≤ 4)
    (hih : i ≠ h) (he : q i = q h) : q i ≠ 0 := by
  intro hi
  have hh : q h = 0 := he.symm.trans hi
  obtain ⟨n, hni, hnh, hd⟩ := H.diff i h hih he
  obtain ⟨hn, _⟩ := H.difference hih he hni hnh hd
  have hn' : q n ≠ 0 := fun e => hn (by rw [e, LinearMap.zero_apply])
  have hi' : p i n ≠ 0 := fun e => H.paired_at_zero hi hn' (by rw [e, map_zero])
  have hh' : p h n ≠ 0 := fun e => H.paired_at_zero hh hn' (by rw [e, map_zero])
  obtain ⟨m, hmn, hm⟩ := H.second_label hw hi hn'
  have hmi : m ≠ i := fun e => hm (e ▸ hi)
  have hmh : m ≠ h := fun e => hm (e ▸ hh)
  apply hd
  apply same_kernel hc (q m) hi' hh' _ _ (H.paired_at_zero hi hm)
  · rw [H.triple m i n hmi hmn hni.symm, hi, LinearMap.zero_apply]
  · rw [H.triple m h n hmh hmn hnh.symm, hh, LinearMap.zero_apply]

private theorem all_nonzero (hih : i ≠ h) (he : q i = q h) (hi : q i ≠ 0) :
    ∀ m, q m ≠ 0 := by
  intro m hm
  have him : i ≠ m := fun e => hi (e ▸ hm)
  have hhm : h ≠ m := fun e => hi (he.trans (e ▸ hm))
  apply H.paired_at_zero hm hi
  rw [he, H.triple h m i hhm hih.symm him.symm, hm, LinearMap.zero_apply]

private theorem label_count [Fintype ι] (hc : 4 ≤ Fintype.card ι)
    (hq : finrank K (Submodule.span K (Set.range q)) ≤ 2) :
    (∃ i h, i ≠ h ∧ q i = q h) ∧
    ∀ (i h n : ι) (w : W), q i ≠ 0 → q h ≠ 0 →
      q i w = 0 → q h w = 0 → q n w ≠ 0 → q i = q h := by
  classical
  let E := Submodule.span K (Set.range q)
  letI : FiniteDimensional K E := FiniteDimensional.span_of_finite K (Set.finite_range q)
  letI : Finite E := Module.finite_of_finite K
  letI : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E ≤ 4 := by
    rw [Module.card_eq_pow_finrank («K» := K), ZMod.card]
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) hq
  let g : ι → E := fun i => ⟨q i, Submodule.subset_span (Set.mem_range_self i)⟩
  constructor
  · by_contra hnone
    have hinj : Function.Injective q :=
      fun i j e => Classical.byContradiction fun hne => hnone ⟨i, j, hne, e⟩
    have hginj : Function.Injective g := fun i j e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective g hginj
    have hsurj := ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by omega⟩).2
    obtain ⟨i, hi⟩ := hsurj 0
    have hi' : q i = 0 := congrArg Subtype.val hi
    have hsum (u v : ι) : ∃ l, q l = q u + q v := by
      obtain ⟨l, hl⟩ := hsurj (g u + g v)
      exact ⟨l, congrArg Subtype.val hl⟩
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card
      (show 1 < Fintype.card ι by omega)
    obtain ⟨n, hni⟩ : ∃ n, n ≠ i := by
      by_cases hui : u = i
      · exact ⟨v, fun h => huv (hui.trans h.symm)⟩
      exact ⟨u, hui⟩
    have hn : q n ≠ 0 := fun h => hni (hinj (h.trans hi'.symm))
    obtain ⟨m, hmi, hmn⟩ : ∃ m, m ≠ i ∧ m ≠ n := by
      by_contra hno
      have hsub : (univ : Finset ι) ⊆ {i, n} := by
        intro m _
        by_contra h
        simp only [mem_insert, mem_singleton, not_or] at h
        exact hno ⟨m, h⟩
      have h := card_le_card hsub
      rw [card_univ, card_pair hni.symm] at h
      omega
    obtain ⟨l, hl⟩ := hsum m n
    have hli : l ≠ i := by
      intro h
      have h₁ := H.paired_at_zero hi' hn
      have h₂ := congrArg (fun f : W →ₗ[K] D => f (p i n)) hl
      change q l (p i n) = (q m + q n) (p i n) at h₂
      rw [h, hi', LinearMap.zero_apply, LinearMap.add_apply,
        H.triple m i n hmi hmn hni.symm, hi', LinearMap.zero_apply, zero_add] at h₂
      exact h₁ h₂.symm
    have hln : l ≠ n := by
      intro h
      rw [h] at hl
      exact hmi (hinj ((add_right_cancel (hl.symm.trans (zero_add (q n)).symm)).trans hi'.symm))
    have hkill : q l (p i n) = 0 := by
      rw [H.triple l i n hli hln hni.symm, hi', LinearMap.zero_apply]
    rw [hl, LinearMap.add_apply, H.triple m i n hmi hmn hni.symm, hi',
      LinearMap.zero_apply, zero_add] at hkill
    exact H.paired_at_zero hi' hn hkill
  intro i h n w hi hh fi fh fn
  let eval : E →ₗ[K] D :=
    { toFun := fun v => v.val w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have gi : g i ≠ 0 := fun he => hi (congrArg Subtype.val he)
  have gh : g h ≠ 0 := fun he => hh (congrArg Subtype.val he)
  have he := same_kernel hcard eval (z := g n) gi gh fi fh fn
  exact congrArg Subtype.val he

private theorem impossible [Fintype ι] [FiniteDimensional K W]
    (hc : 4 ≤ Fintype.card ι) (hw : finrank K W = 2)
    (hq : finrank K (Submodule.span K (Set.range q)) ≤ 2) : False := by
  classical
  letI : Finite W := Module.finite_of_finite K
  letI : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card W ≤ 4 := by
    rw [Module.card_eq_pow_finrank («K» := K), ZMod.card, hw]
    decide
  obtain ⟨⟨i, h, hih, he⟩, uniq⟩ := H.label_count hc hq
  have hi := H.repeated_nonzero hw hcard hih he
  have hnz := H.all_nonzero hih he hi
  obtain ⟨n, hni, hnh, hd⟩ := H.diff i h hih he
  obtain ⟨hn, hz⟩ := H.difference hih he hni hnh hd
  have same (u v : ι) (hun : u ≠ n) (hvn : v ≠ n) : q u = q v :=
    uniq u v n _ (hnz u) (hnz v) (hz u hun) (hz v hvn) hn
  have at_column (u v : ι) (hun : u ≠ n) (hvn : v ≠ n) (huv : u ≠ v) :
      p u n ≠ p v n ∧ q i (p u n - p v n) = 0 := by
    obtain ⟨m, hmu, hmv, hdiff⟩ := H.diff u v huv (same u v hun hvn)
    obtain ⟨hm, hz'⟩ := H.difference huv (same u v hun hvn) hmu hmv hdiff
    have hmn : m = n := by
      by_contra hmn
      apply hm
      rw [same m u hmn hun]
      exact hz' u hmu.symm
    subst m
    exact ⟨hdiff, hz' i hni.symm⟩
  obtain ⟨l, hli, hlh, hln⟩ : ∃ l, l ≠ i ∧ l ≠ h ∧ l ≠ n := by
    by_contra hnone
    have hs : (univ : Finset ι) ⊆ {i, h, n} := by
      intro l _
      by_contra hno
      simp only [mem_insert, mem_singleton, not_or] at hno
      exact hnone ⟨l, hno⟩
    have hh := card_le_card hs
    rw [card_univ, card_insert_of_notMem (by simp [hih, hni.symm]), card_pair hnh.symm] at hh
    omega
  obtain ⟨hil, hil'⟩ := at_column i l hni.symm hln hli.symm
  have hhl := (at_column h l hnh.symm hln hlh.symm).1
  obtain ⟨z, hzi⟩ : ∃ z, q i z ≠ 0 := by
    by_contra hzero
    apply hi
    exact LinearMap.ext fun x => Classical.byContradiction fun hx => hzero ⟨x, hx⟩
  have heq := same_kernel hcard (q i) (sub_ne_zero.mpr hd) (sub_ne_zero.mpr hil)
    (hz i hni.symm) hil' hzi
  exact hhl (sub_right_inj.mp heq)

end PencilRows

/-- On at least four vertices, labels spanning at most two dimensions
and satisfying the symmetric triple identity have a common nonzero
kernel vector, provided zero labels have spanning rows and rows with
equal labels differ away from their two diagonal positions. -/
theorem pencil_common_kernel [Fintype ι] [FiniteDimensional K W]
    (p : ι → ι → W) (q : ι → W →ₗ[K] D)
    (hc : 4 ≤ Fintype.card ι) (hw : finrank K W = 2)
    (hq : finrank K (Submodule.span K (Set.range q)) ≤ 2)
    (hs : ∀ i j, p i j = p j i)
    (hz : ∀ i, q i = 0 → Submodule.span K {w | ∃ j, j ≠ i ∧ p i j = w} = ⊤)
    (hd : ∀ i h, i ≠ h → q i = q h → ∃ n, n ≠ i ∧ n ≠ h ∧ p i n ≠ p h n)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → q i (p j k) = q j (p i k)) :
    ∃ w : W, w ≠ 0 ∧ ∀ i, q i w = 0 := by
  by_contra hnone
  apply PencilRows.impossible (p := p) (q := q) ⟨hs, hz, hd, ht, ?_⟩ hc hw hq
  intro w hw'
  exact Classical.byContradiction fun hne => hnone ⟨w, hne, hw'⟩

#print axioms pencil_common_kernel

end BinaryHull
