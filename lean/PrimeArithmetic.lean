import Std

/-! Prime numbers and Fermat's little theorem. The permutation argument
is also used in Gauss's lemma for the multiplier three. -/

namespace PrimeArithmetic

theorem dvd_sub_of_mod_eq {x y d : Nat} (h : x % d = y % d) :
    d ∣ y - x := by
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  rw [h] at hx
  exact ⟨y / d - x / d, by rw [Nat.mul_sub]; omega⟩

/-- Std has no Nat.Prime. Use its elementary definition by divisors. -/
def Prime (q : Nat) : Prop := 1 < q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

theorem coprime_of_prime {q n : Nat} (hq : Prime q) (hn : ¬q ∣ n) :
    q.Coprime n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hd'
  rcases hq.2 d hd with h | h
  · exact h
  · exact (hn (h ▸ hd')).elim

/-! Fermat's little theorem via the permutation of the reduced residues. -/

def shiftedProduct : List Nat → Nat
  | [] => 1
  | a :: t => (a+1) * shiftedProduct t

theorem productInsert (s t : List Nat) (a : Nat) :
    shiftedProduct (s ++ a :: t) = (a+1) * shiftedProduct (s ++ t) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, shiftedProduct, ih, Nat.mul_left_comm (x+1) (a+1)]

theorem productsEqual {s t : List Nat}
    (h : s.Nodup) (hs : ∀ a ∈ s, a ∈ t) (hl : s.length = t.length) :
    shiftedProduct s = shiftedProduct t := by
  induction s generalizing t with
  | nil =>
    have ht : t = [] := by simpa using hl.symm
    subst t
    rfl
  | cons x xs ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (hs x (by simp))
    rw [shiftedProduct, productInsert]
    rw [List.nodup_cons] at h
    have hmem : ∀ a ∈ xs, a ∈ u ++ v := by
      intro a ha
      have h' := hs a (List.mem_cons.mpr (.inr ha))
      rw [List.mem_append, List.mem_cons] at h'
      rcases h' with hl | rfl | hr
      · exact List.mem_append.mpr (.inl hl)
      · exact (h.1 ha).elim
      · exact List.mem_append.mpr (.inr hr)
    have heq : xs.length = (u ++ v).length := by
      simp only [List.length_cons, List.length_append] at hl ⊢
      omega
    rw [ih h.2 hmem heq]

theorem cancelMod {x y a q : Nat} (hc : q.Coprime a)
    (h : x*a % q = y*a % q) : x % q = y % q := by
  have half : ∀ u v : Nat, u ≤ v → u*a % q = v*a % q → u % q = v % q := by
    intro u v huv he
    have hd := dvd_sub_of_mod_eq he
    rw [← Nat.sub_mul] at hd
    obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_right hd
    rw [← Nat.add_mul_mod_self_left u q k, ← hk]
    rw [Nat.add_sub_of_le huv]
  rcases Nat.le_total x y with hx | hy
  · exact half _ _ hx h
  · exact (half _ _ hy h.symm).symm

private def shiftedMap (q a i : Nat) : Nat := (i+1)*a % q - 1

private theorem mapValue {q a i : Nat} (hc : q.Coprime a) (hi : i < q-1) :
    shiftedMap q a i + 1 = (i+1)*a % q := by
  have h : (i+1)*a % q ≠ 0 := by
    intro hz
    have hd := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz)
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  unfold shiftedMap
  omega

private theorem rangeDistinct (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range, List.mem_singleton] at ha hb
    omega

private theorem mapRange {q a : Nat} (hc : q.Coprime a) :
    shiftedProduct ((List.range (q-1)).map (shiftedMap q a)) =
      shiftedProduct (List.range (q-1)) := by
  apply productsEqual
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (rangeDistinct _))
    intro i j hi hj hij he
    rw [List.mem_range] at hi hj
    have hr := congrArg (fun n : Nat => n+1) he
    dsimp at hr
    rw [mapValue hc hi, mapValue hc hj] at hr
    have hh := cancelMod hc hr
    rw [Nat.mod_eq_of_lt (show i+1 < q by omega),
        Nat.mod_eq_of_lt (show j+1 < q by omega)] at hh
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi ⊢
    have hv := mapValue hc hi
    have hb := Nat.mod_lt ((i+1)*a) (show 0 < q by omega)
    omega
  · exact List.length_map _

theorem modTimes {a b c d q : Nat}
    (h : a % q = b % q) (h' : c % q = d % q) : a*c % q = b*d % q := by
  rw [Nat.mul_mod, Nat.mul_mod b d, h, h']

private theorem mapProduct {q a : Nat} (hc : q.Coprime a) (xs : List Nat)
    (h : ∀ i ∈ xs, i < q-1) :
    shiftedProduct (xs.map (shiftedMap q a)) % q =
    (a^xs.length * shiftedProduct xs) % q := by
  induction xs with
  | nil => simp [shiftedProduct]
  | cons i t ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ t, j < q-1 := fun j hj => h j (List.mem_cons.mpr (.inr hj))
    rw [List.map_cons, shiftedProduct, mapValue hc hi, Nat.mod_mul_mod,
        List.length_cons, shiftedProduct]
    calc
      _ = ((i+1)*a * (a^t.length * shiftedProduct t)) % q := modTimes rfl (ih ht)
      _ = _ := by
        rw [Nat.pow_succ', Nat.mul_assoc (i+1) a, ← Nat.mul_assoc a,
            Nat.mul_left_comm (i+1) (a*a^t.length)]

theorem productUnit {q : Nat} (hq : Prime q) (xs : List Nat)
    (h : ∀ i ∈ xs, i < q-1) : q.Coprime (shiftedProduct xs) := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons i t ih =>
    rw [shiftedProduct]
    apply Nat.Coprime.mul_right
    · apply coprime_of_prime hq
      intro hdiv
      have hi := h i (by simp)
      have hb := Nat.le_of_dvd (show 0 < i+1 by omega) hdiv
      omega
    · exact ih (fun j hj => h j (List.mem_cons.mpr (.inr hj)))

/-- Fermat's little theorem, with no further number-theory assumptions. -/
theorem fermat {q a : Nat} (hq : Prime q) (ha : ¬q ∣ a) :
    a^(q-1) % q = 1 := by
  have hc := coprime_of_prime hq ha
  have hr : ∀ i ∈ List.range (q-1), i < q-1 := fun _ h => List.mem_range.mp h
  have hm := mapProduct hc _ hr
  rw [mapRange hc, List.length_range] at hm
  have hu := productUnit hq _ hr
  have he : a^(q-1) % q = 1 % q := by
    apply cancelMod hu
    rw [Nat.one_mul]
    exact hm.symm
  rwa [Nat.mod_eq_of_lt hq.1] at he

#print axioms fermat

end PrimeArithmetic
