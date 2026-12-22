import AnchorExceptions
import AnchorThree
import AnchorGrowth
import AnchorProducts
import AnchorLast

/-!
# Two arbitrary binary input maps require degree at least 2n+2

For n ≥ 7 a diagonal of size n over a binary field of degree 2n+1
would give three lists. At least one pair has three exceptional
coordinates. The two column ratios in that pair force a nontrivial
shift in their common coordinates, in contradiction to the decoder.
-/

namespace BinaryAnchor

open Module Submodule BinaryHull

local notation "K" => ZMod 2
variable {n : ℕ} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

namespace Triple

variable {X Y Z : (Fin n → K) →ₗ[K] L} {f : L →ₗ[K] K}
    (h : Triple X Y Z f) (hn : 7 ≤ n) (hd : finrank K L = 2*n+1)

include h hd in
theorem output_kernel : finrank K (LinearMap.ker (output f Z)) = n+1 := by
  have hs : Function.Surjective (output f Z) :=
    fun v => ⟨X v * Y 1,by rw [h.decode,mul_one]⟩
  have hr := (output f Z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,coordinate_rank,hd] at hr
  omega

include h hn hd

theorem three_impossible (s : Finset (Fin n)) {t : L}
    (hs : s.card = 3) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hin : ∀ i ∈ s, t * column X i = column Y i)
    (hout : ∀ i ∉ s, column X i = column Y i)
    (hw : width X Y ≤ n+1) (hw' : n+1 < width (scale t X) Y) : False := by
  have hdim := h.overlap_rank
  obtain ⟨p,q,j,hp,hq,hj,hpq,hpj,hqj,hyq,hyj⟩ :=
    three_exceptional X Y (transfer X Y) (overlap X Y) s t h.injective h.swap.injective
      (by omega) h.transfer_spec h.transfer_cross hs ht ht1 hin
      (fun i hi => ⟨⟨_,(hout i hi).symm⟩,h.transfer_value (hout i hi)⟩)
  obtain ⟨u,hu,ha⟩ := three_span Y s t h.swap.injective hs ht1 hp hq hj hpq hpj hqj hyq hyj
  have ha4 := three_growth X Y s t h.injective h.swap.injective hs ht hin hout
    (h.spans_distinct hn hd)
  have hr : finrank K (columnsOn Y sᶜ) = n-3 := by
    rw [columnsOn_rank Y sᶜ h.swap.injective, Finset.card_compl, Fintype.card_fin,hs]
  obtain ⟨hU,hb,w,hw₁,hw₀,hw₂⟩ :=
    anchor_growth (columnsOn Y sᶜ) (columnsOn Y s) (LinearMap.ker (output f Z)) hn hd ht hu
      ha ha4 hr (h.remaining_growth hs hin hout hw') (h.output_kernel hd).le
      (h.exception_products ht hin hout)
  exact h.no_shift s ht ht1 hin hout hp hq hpq hyq hU hb hw₁ hw₀ hw₂

theorem few_exceptions : ¬ 3 ≤ (exceptions X Y).card := by
  intro hs
  obtain ⟨X',f',s,t,h',hc,ht,ht1,hin,hout,hw,hw'⟩ := h.two_ratios hn hd hs
  exact h'.three_impossible hn hd s hc ht ht1 hin hout hw hw'

theorem impossible : False := by
  rcases h.three_somewhere hn hd with hx | hy | hz
  · exact h.few_exceptions hn hd hx
  · exact h.cycle.few_exceptions hn hd hy
  · exact h.cycle.cycle.few_exceptions hn hd hz

#print axioms output_kernel
#print axioms three_impossible
#print axioms few_exceptions
#print axioms impossible

end Triple

theorem no_maps (hn : 7 ≤ n) (hd : finrank K L = 2*n+1)
    (X Y : (Fin n → K) →ₗ[K] L) (D : L →ₗ[K] (Fin n → K))
    (h : ∀ u v, D (X u * Y v) = u*v) : False := by
  obtain ⟨_,_,h'⟩ := of_maps (by omega) X Y D h
  exact h'.impossible hn hd

#print axioms no_maps

end BinaryAnchor

namespace BinarySubrank

open Module

variable {n : ℕ} {L : Type} [Field L] [Algebra (ZMod 2) L] [CharP L 2]
  [FiniteDimensional (ZMod 2) L]

theorem Ordinary.minimum (h : Ordinary L n) (hn : 7 ≤ n) :
    2*n+2 ≤ finrank (ZMod 2) L := by
  have hu := h.degree_bound
  unfold degreeNeeded at hu
  obtain ⟨X,Y,D,hD⟩ := h
  by_contra! he
  exact BinaryAnchor.no_maps hn (by split_ifs at hu <;> omega) X Y D hD

theorem maps_minimum (hn : 7 ≤ n)
    (X Y : (Fin n → ZMod 2) →ₗ[ZMod 2] L) (D : L →ₗ[ZMod 2] (Fin n → ZMod 2))
    (h : ∀ u v, D (X u * Y v) = u*v) :
    2*n+2 ≤ finrank (ZMod 2) L :=
  Ordinary.minimum ⟨X,Y,D,h⟩ hn

#print axioms Ordinary.minimum
#print axioms maps_minimum

end BinarySubrank
