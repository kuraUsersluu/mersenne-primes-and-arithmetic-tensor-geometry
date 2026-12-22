import FourLists

/-!
# Moving one monomial in a quotient

After the replies at five, six and seven, candidates with the prescribed
number of ones differ by T times a polynomial of small norm. Its negative
coefficient, if present, is at the given degree d. A second coefficient
comparison determines the positive coefficient when little mass remains
outside d.
-/

open Polynomial FourFixed FourRoots PowerMoments FourMass
namespace FourTransfer

theorem factor (P Q : Data) (h5 : moment P 5 = moment Q 5)
    (h6 : moment P 6 = moment Q 6) (h7 : moment P 7 = moment Q 7) :
    ∃ A, record P - record Q = triple A := by
  let f := record P - record Q
  have e5 : f.eval 32 = 0 := by
    change f.eval (2^5) = 0
    rw [eval_sub,sample,sample,h5,sub_self]
  have e6 : f.eval 64 = 0 := by
    change f.eval (2^6) = 0
    rw [eval_sub,sample,sample,h6,sub_self]
  have e7 : f.eval 128 = 0 := by
    change f.eval (2^7) = 0
    rw [eval_sub,sample,sample,h7,sub_self]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr e5)
  rw [hg] at e6 e7
  obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) e6))
  have e7' := next_root (by decide) e7
  rw [hk] at e7'
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr (next_root (by decide) e7'))
  refine ⟨-r,?_⟩
  change f = triple (-r)
  rw [hg,hk,hr,triple]
  ring

theorem coefficients (P F : Data) (B : ℤ[X]) (m d : ℤ)
    (he : record P - record F = triple B)
    (hc : ∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=d then 1 else 0)) :
    ∀ j, atIndex (record P) j = atIndex (record F) j + (if j=m then 262144 else 0) -
      (if j=m+1 then 14336 else 0) + (if j=m+2 then 224 else 0) -
      (if j=m+3 then 1 else 0) - (if j=d then 262144 else 0) +
      (if j=d+1 then 14336 else 0) - (if j=d+2 then 224 else 0) +
      (if j=d+3 then 1 else 0) := by
  intro j
  have h := triple_coeff B j
  rw [← he,at_sub,hc,hc,hc,hc] at h
  simp only [mul_sub,mul_ite,mul_one,mul_zero, show j-1=m ↔ j=m+1 by omega,
    show j-2=m ↔ j=m+2 by omega,show j-3=m ↔ j=m+3 by omega,
    show j-1=d ↔ j=d+1 by omega,show j-2=d ↔ j=d+2 by omega,
    show j-3=d ↔ j=d+3 by omega] at h
  omega

private theorem lower (P F : Data) (B : ℤ[X]) (m d : ℤ) (hd : 0 < d) (hne : m ≠ d)
    (he : record P - record F = triple B)
    (hc : ∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=d then 1 else 0)) :
    261920 ≤ atIndex (record F) d := by
  have h := coefficients P F B m d he hc d
  rw [if_neg hne.symm,if_pos rfl, if_neg (show d ≠ d+1 by omega),
    if_neg (show d ≠ d+2 by omega),if_neg (show d ≠ d+3 by omega)] at h
  have := (mass P d hd).1
  split_ifs at h <;> omega

private theorem adjacent (P F : Data) (B : ℤ[X]) (m d : ℤ) (hd : 3 ≤ d)
    (hm : 1 ≤ m) (hne : m ≠ d) (he : record P - record F = triple B)
    (hc : ∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=d then 1 else 0))
    (ht : (moment F 0:ℤ) - ones F - atIndex (record F) d < 14335) :
    m+1 = d := by
  by_contra hmd
  have h := coefficients P F B m d he hc (m+1)
  rw [if_neg (show m+1 ≠ m by omega),if_pos rfl,if_neg (show m+1 ≠ m+2 by omega),
    if_neg (show m+1 ≠ m+3 by omega),if_neg hmd,if_neg (show m+1 ≠ d+1 by omega)] at h
  have := (mass P (m+1) (by omega)).1
  have := two_terms F (m+1) d (by omega) (by omega) hmd
  split_ifs at h <;> omega

/-- Under the small mass bound the two possible quotients are zero
and X^(d−1)−X^d. The more general conclusion also applies at d = 3. -/
theorem move (P F : Data) (B : ℤ[X]) (d : ℤ) (hd : 3 ≤ d)
    (hs : moment P 0 = moment F 0) (ho : ones P = ones F)
    (hm : moment F 0 ≤ ones F + 360753) (hf : 346000 ≤ atIndex (record F) d)
    (he : record P - record F = triple B) :
    ∃ m : ℤ, 1 ≤ m ∧
      (∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=d then 1 else 0)) ∧
      ((moment F 0:ℤ) - ones F - atIndex (record F) d < 14335 →
        (m = d ∨ m+1 = d) ∧
        ∀ j : ℤ, 0 < j → j < m → atIndex (record P) j = atIndex (record F) j) := by
  have h1 : B.eval 1 = 0 := by
    have e : (triple B).eval (2^0) = 0 := by
      rw [← he,eval_sub,sample,sample,hs,sub_self]
    simp only [pow_zero,triple,eval_mul,eval_sub,eval_X,eval_C] at e
    omega
  have h0 : B.eval 0 = 0 := by
    have e : (triple B).eval 0 = 0 := by
      rw [← he,eval_sub,sample_zero,sample_zero,ho,sub_self]
    simp only [triple,eval_mul,eval_sub,eval_X,eval_C] at e
    omega
  have hn : norm B < 4 := by
    have h := record_bound hs
    rw [he,hs,ho] at h
    have := triple_bound B
    omega
  rcases norm_two_coeff h1 h0 hn with h | ⟨m,j,hmp,hjp,hne,hc⟩
  · have hp : record P = record F := by
      apply sub_eq_zero.mp
      rw [he,h]
      simp [triple]
    refine ⟨d, by omega, ?_, fun _ => ⟨Or.inl rfl, ?_⟩⟩
    · intro j
      simp [h,atIndex]
    · intro j _ _
      rw [hp]
  have hj : j = d := by
    by_contra h
    have := lower P F B m j hjp hne he hc
    have := two_terms F j d hjp (by omega) h
    omega
  subst j
  refine ⟨m,by omega,hc,?_⟩
  intro ht
  have hmd := adjacent P F B m d hd (by omega) hne he hc ht
  refine ⟨Or.inr hmd,?_⟩
  intro j _ hj
  have h := coefficients P F B m d he hc j
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)] at h
  omega

theorem form (P F : Data) (B : ℤ[X]) (m : ℤ)
    (he : record P - record F = triple B)
    (hc : ∀ j : ℤ, atIndex B j = (if j=m then 1 else 0) - (if j=3 then 1 else 0)) :
    ∀ j, atIndex (record P) j = atIndex (record F) j + (if j=m then 262144 else 0) -
      (if j=m+1 then 14336 else 0) + (if j=m+2 then 224 else 0) -
      (if j=m+3 then 1 else 0) - (if j=3 then 262144 else 0) +
      (if j=4 then 14336 else 0) - (if j=5 then 224 else 0) + (if j=6 then 1 else 0) :=
  coefficients P F B m 3 he hc

#print axioms factor
#print axioms coefficients
#print axioms move
#print axioms form
end FourTransfer
