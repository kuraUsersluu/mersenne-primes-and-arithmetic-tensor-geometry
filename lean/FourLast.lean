import FourComparison
import FourShort
import FourThird
import FourTail

/-!
# Choosing order one or three after the three common replies

All comparisons are between arbitrary candidates P, Q and the reference
input F. Only the coefficient restrictions deduced from the reference
pair enter the choice.
-/

open Polynomial FourFixed FourRoots PowerMoments FourMass FourComparison
namespace FourLast
variable {P Q F : Data} {d : ℤ}

private theorem at_order (i : ℕ) (h : moment P i = moment Q i) :
    (record P).eval (2^i) = (record Q).eval (2^i) := by rw [sample,sample,h]

theorem third (c : Candidates P Q F 3) (ht : ones P < 75497472)
    (hf : 232 ≤ atIndex (record F) 5) (h : moment P 3 = moment Q 3) : False := by
  obtain ⟨A,B,m,k⟩ := FourComparison.compare c (y:=8) (by decide) (at_order 3 h)
  have hx := c.extra
  have hs := c.sizeF
  have ho := c.same
  obtain ⟨ha0,ha⟩ := k.small ht
  refine FourThird.exclude (atIndex A) (atIndex (triple A)) (atIndex (record F))
    (atIndex (record P)) m k.position ⟨k.constant.1,by omega,k.div⟩ k.leading k.lower
    k.one k.root k.weight ha (triple_coeff A) (le_term k.eqA)
    (fun j hj => (mass P j hj).1) ?_
    (FourTransfer.form P F B m k.eqB k.coeffB) ?_ c.many hf
  · intro j hj
    have := mass P j hj
    omega
  · intro js hn hp
    have := FourLists.upper F js hn hp
    omega

private theorem below {m : ℤ} {A : ℤ[X]} (he : record P - record Q = triple A)
    (hm : m ≤ d) (hd : 3 ≤ d)
    (hf : ∀ j : ℤ, 0 < j → j < m → atIndex (record P) j = atIndex (record F) j)
    (h1 : moment F 0 ≤ ones F + 360753) (h2 : 348400 ≤ atIndex (record F) d)
    (h3 : 232 ≤ atIndex (record F) (d+2)) (js : List ℤ) (hn : js.Nodup)
    (hj : ∀ i ∈ js, 0 < i ∧ i < m) : (js.map (atIndex (triple A))).sum ≤ 12121 := by
  have hu : (js.map (atIndex (triple A))).sum ≤ (js.map (atIndex (record F))).sum := by
    apply FourLists.sum_le
    intro j h
    obtain ⟨ha,hb⟩ := hj j h
    rw [← hf j ha hb]
    exact le_term he j ha
  have hd' : d ∉ js := fun h => by have := hj d h; omega
  have hd2 : d+2 ∉ js := fun h => by have := hj (d+2) h; omega
  have hv := FourLists.upper F (d::(d+2)::js) (by simp [hd',hd2,hn]) (by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with h|h|h
    · omega
    · omega
    · exact (hj i h).1)
  simp only [List.map_cons,List.sum_cons] at hv
  omega

theorem short (c : Candidates P Q F d) (hd : 4 ≤ d ∧ d ≤ 6)
    (hf : 348169 ≤ atIndex (record F) d) (hf' : 5 ≤ d → 348400 ≤ atIndex (record F) d)
    (h2 : 232 ≤ atIndex (record F) (d+2)) (h : moment P 1 = moment Q 1) : False := by
  obtain ⟨A,B,m,k⟩ := FourComparison.compare c (y:=2) (by decide) (at_order 1 h)
  have hu : moment F 0 ≤ ones F + 360753 := by rw [← c.sizeF,← c.same]; exact c.extra
  obtain ⟨hm,hf0⟩ := k.moved (by omega)
  have hl := k.position
  have hw : atIndex A 0 ≤ 2^m.toNat - 2 := by simpa using k.weight
  have ha : 18 ∣ atIndex A 0 := k.div
  have h0 := k.constant.1
  have h5 : 5 ≤ m := by
    by_contra hh
    have hv : m.toNat = 2 ∨ m.toNat = 3 ∨ m.toNat = 4 := by omega
    rcases hv with v|v|v <;> rw [v] at hw <;> norm_num at hw <;> omega
  exact FourShort.short (atIndex A) (atIndex (triple A)) m ⟨h5,by omega⟩ h0 ha
    k.leading k.lower k.one k.root (fun j hj => by simp [atIndex,hj]) (triple_coeff A)
    (below k.eqA (by omega) (by omega) hf0 hu (hf' (by omega)) h2)

theorem one (c : Candidates P Q F d) (hd : d ≤ 9)
    (hs : moment F 0 ≤ ones F + 348625) (h : moment P 1 = moment Q 1) : False := by
  obtain ⟨A,B,m,k⟩ := FourComparison.compare c (y:=2) (by decide) (at_order 1 h)
  have hd0 := c.degree
  have hf := c.many
  obtain ⟨hm,hf0⟩ := k.moved (by omega)
  have hb (j : ℤ) (hj : 0 < j) (hj' : j < m) : atIndex (triple A) j ≤ 2625 := by
    have hx := le_term k.eqA j hj
    rw [hf0 j hj hj'] at hx
    have := two_terms F j d hj (by omega) (by omega)
    omega
  have ha : 18 ∣ atIndex A 0 := k.div
  have h0 := k.constant.1
  have ht := FourTail.bound (atIndex A) m k.position (by omega) (by omega) k.leading
    k.one k.root (FourIndex.follow _ _ m k.bound (triple_coeff A) hb)
  omega

#print axioms third
#print axioms short
#print axioms one
end FourLast
