import FourExceptionalCandidates
import FourTail

/-!
# The last order in the exceptional case

The replies at orders four, five and seven agree with the reference
input. Two candidates giving opposite answers cannot also agree at
order one. The hypotheses concern the actual power sums and the number
of copies of one in the input.
-/

open Polynomial FourFixed FourRoots PowerMoments FourMass
namespace FourExceptional

private theorem at_two {P Q : Data} {A : ℤ[X]} (he : record P - record Q = alt A)
    (hs : moment P 1 = moment Q 1) : A.eval 2 = 0 := by
  have h : (alt A).eval (2^1) = 0 := by
    rw [← he,eval_sub,sample,sample,hs,sub_self]
  simp only [pow_one,alt,eval_mul,eval_sub,eval_X,eval_C] at h
  omega

private theorem constant {P Q : Data} {A : ℤ[X]} {t : ℕ} (ht : t < 3*37748736)
    (hq : moment Q 0 = t+348625) (hop : ones P = t) (hoq : ones Q ≠ t)
    (hr : ones P % 36 = ones Q % 36) (he : record P - record Q = alt A)
    (h2 : A.eval 2 = 0) : 18 ≤ atIndex A 0 ∧ atIndex A 0 < 1728 := by
  have h := at_origin he
  have hm := mass Q 1 (by decide)
  have hdiv : (36:ℤ) ∣ 65536 * atIndex A 0 := by rw [← h]; omega
  have heven : (2:ℤ) ∣ atIndex A 0 := by
    obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr h2)
    rw [at_zero,hR,eval_mul,eval_sub,eval_X,eval_C]
    exact ⟨-R.eval 0, by ring⟩
  omega

private theorem estimate {P Q : Data} {A : ℤ[X]} {t : ℕ}
    (hp : moment P 0 = t+348625) (hq : moment Q 0 = t+348625) (hop : ones P = t)
    (he : record P - record Q = alt A) (h1 : A.eval 1 = 0)
    (h0 : 18 ≤ atIndex A 0) (j : ℤ) :
    -(65536 * atIndex A 0 + 348625) ≤ 58703 * atIndex A j ∧
       58703 * atIndex A j ≤ 65536 * atIndex A 0 + 348625 := by
  have h := at_origin he
  have hn := record_bound (hp.trans hq.symm)
  rw [he] at hn
  have hb := alt_bound A
  have hj := twice_abs_at h1 j
  have := le_abs_self (atIndex A j)
  have := neg_le_abs (atIndex A j)
  omega

private theorem contradiction {A : ℤ[X]} {p : ℤ → ℤ} {m : ℤ}
    (c : Difference (atIndex A) (atIndex (alt A)) p m)
    (h1 : A.eval 1 = 0) (h2 : A.eval 2 = 0) : False := by
  have hz : ∀ j, 10 < j → atIndex A j = 0 := by
    apply degree A
    intro j hj hn he
    have h := c.le (j+3) (by omega)
    rw [he,c.shape.degree (j+3) (by omega)] at h
    have := c.high j hj
    omega
  have hm : 2 ≤ m ∧ m ≤ 10 := by have := c.shape.position; omega
  obtain ⟨hm1,hz',hb⟩ := c.leading hz
    ((FourLists.one A 10 (by decide) hz).trans h1)
    ((FourLists.eval A 2 10 (by decide) hz).trans h2)
  obtain ⟨hl,ht⟩ := FourTail.bound (atIndex A) m hm.1 hm.2 c.constant.1 hm1
    ((FourLists.one A m (by omega) hz').trans h1)
    ((FourLists.eval A 2 m (by omega) hz').trans h2)
    (c.follow hb)
  obtain ⟨h0',h1',h2'⟩ := ht (by omega)
  exact c.impossible h0' h1' h2'

/-- In this branch the fourth reply separates any two inputs with
the prescribed common size and residue but different decisions. -/
theorem exclude (P Q : Data) (t : ℕ) (ht : t < 3*37748736)
    (hp : moment P 0 = t+348625) (hq : moment Q 0 = t+348625)
    (hop : ones P = t) (hoq : ones Q ≠ t) (hr : ones P % 36 = ones Q % 36)
    (hs : ∀ i ∈ [4,5,7], moment P i = moment [(0,t),(10,348393),(12,232)] i)
    (he : ∀ i ∈ [1,4,5,7], moment P i = moment Q i) : False := by
  obtain ⟨m,hm⟩ := candidates P t hp hop hs
  obtain ⟨A,hA⟩ := divide (P:=P) (Q:=Q) (fun i hi => he i (List.mem_cons_of_mem 1 hi))
  have h1 := at_one hA (hp.trans hq.symm)
  have h2 := at_two hA (he 1 (by simp))
  have h0 := constant ht hq hop hoq hr hA h2
  apply contradiction (A:=A) (p:=atIndex (record P)) (m:=m) _ h1 h2
  refine ⟨hm,h0,fun j hj => by simp [atIndex,hj],alt_coeff A,?_,estimate hp hq hop hA h1 h0.1⟩
  intro j hj
  rw [← hA,at_sub]
  exact sub_le_self _ (mass Q j hj).1

#print axioms exclude
end FourExceptional
