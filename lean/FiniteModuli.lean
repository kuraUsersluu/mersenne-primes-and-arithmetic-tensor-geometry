import FactorCongruence

/-!
# The admissible moduli for a set of prime exponents

Take p to be the least exponent. Each larger q contributes exactly one
divisibility condition. A single residue class of multipliers works if
all those conditions hold.
-/

namespace ExponentProducts

def pair (p q : ℕ) := M 2 (q-p) * M 2 (q+p)

variable {p q m : ℕ} {c d : ZMod m}

private theorem unit_two (hm : Odd m) : IsUnit (2 : ZMod m) := by
  simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)

theorem determinant (hle : p ≤ q) :
    (2 : ZMod m)^p * (2^q-1)^2 - 2^q * (2^p-1)^2 = 2^p * (pair p q : ZMod m) := by
  rw [pair, Nat.cast_mul, cast_M_mod (by decide), cast_M_mod (by decide),
    Nat.cast_ofNat, pow_add]
  have h : (2 : ZMod m)^q = 2^p * 2^(q-p) := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [h]
  ring

theorem at_second (hm : Odd m) (hle : p ≤ q) (hp : Matches 2 c p) :
    Matches 2 c q ↔ m ∣ pair p q := by
  have u := unit_two hm
  rw [Matches,Nat.cast_ofNat] at hp ⊢
  have um := (IsUnit.mul_iff.mp (hp.symm ▸ u.pow p : IsUnit (c * (2^p - 1)^2))).2
  have cancel (x y : ZMod m) : x = y ↔ x*(2^p-1)^2 = y*(2^p-1)^2 :=
    ⟨fun h => by rw [h], um.mul_right_cancel⟩
  have zero (x : ZMod m) : 2^p * x = 0 ↔ x = 0 :=
    ⟨fun h => (u.pow p).mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h,mul_zero]⟩
  rw [cancel, mul_right_comm c, hp, ← sub_eq_zero, determinant hle,
    zero,ZMod.natCast_eq_zero_iff]

theorem unique (hm : Odd m) (hc : Matches 2 c p) (hd : Matches 2 d p) : c = d := by
  rw [Matches,Nat.cast_ofNat] at hc hd
  have u := (unit_two hm).pow p
  have h := (IsUnit.mul_iff.mp (hc.symm ▸ u : IsUnit (c * (2^p-1)^2))).2
  exact h.mul_right_cancel (hc.trans hd.symm)

theorem coprime_pair (hp : p.Prime) (hq : q.Prime) (hl : p < q) :
    (M 2 p).Coprime (pair p q) := by
  have h := (Nat.coprime_primes hp hq).mpr hl.ne
  have hd : p.gcd (q-p) = 1 := (Nat.coprime_sub_self_right hl.le).mpr h
  have hs : p.gcd (q+p) = 1 := Nat.coprime_add_self_right.mpr h
  rw [pair, Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_iff_gcd_eq_one, gcd_M, gcd_M, hd, hs]
  decide

theorem admissible (hm : Odd m) (hp : p.Prime) (S : Set ℕ)
    (hne : S.Nonempty) (hS : ∀ q ∈ S, q.Prime ∧ p < q) :
    (∃! c : ZMod m, Matches 2 c p ∧ ∀ q ∈ S, Matches 2 c q) ↔
      ∀ q ∈ S, m ∣ pair p q := by
  constructor
  · rintro ⟨c,⟨hc,ht⟩,_⟩ q hq
    exact (at_second hm (hS q hq).2.le hc).mp (ht q hq)
  · intro h
    obtain ⟨q,hq⟩ := hne
    have u := (ZMod.isUnit_iff_coprime (M 2 p) m).mpr
      ((coprime_pair hp (hS q hq).1 (hS q hq).2).of_dvd_right (h q hq))
    rw [cast_M_mod (by decide)] at u
    obtain ⟨c,hc⟩ := (u.pow 2).dvd (a:=((2:ℕ):ZMod m)^p)
    have hcp : Matches 2 c p := by rw [Matches, mul_comm, ← hc]
    exact ⟨c, ⟨hcp, fun r hr => (at_second hm (hS r hr).2.le hcp).mpr (h r hr)⟩,
      fun _ ht => unique hm ht.1 hcp⟩

theorem pair_min (hp : 5 ≤ p) (hq : p < q) (ho : p%2 = 1) (ho' : q%2 = 1) :
    12285 ≤ pair p q := by
  have hu (i j : ℕ) (h : i ≤ j) : M 2 i ≤ M 2 j :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 1
  exact Nat.mul_le_mul (hu 2 (q-p) (by omega)) (hu 12 (q+p) (by omega))

theorem odd_pair (hp : 5 ≤ p) (hq : p < q) : Odd (pair p q) := by
  have ho (i : ℕ) (hi : 0 < i) : Odd (M 2 i) := by
    have h := Nat.pow_dvd_pow 2 hi
    rw [pow_one] at h
    have ht := Nat.two_pow_pos i
    rw [M,Nat.odd_iff]
    omega
  exact (ho _ (by omega : 0 < q-p)).mul (ho _ (by omega : 0 < q+p))

theorem pair_attained (hp : p.Prime) (hq : q.Prime) (hl : 5 ≤ p) (h : p < q) :
    ∃! c : ZMod (pair p q), Matches 2 c p ∧ Matches 2 c q := by
  have h1 := admissible (odd_pair hl h) hp {q} (Set.singleton_nonempty q)
    (by simpa using And.intro hq h)
  simpa using h1

#print axioms determinant
#print axioms at_second
#print axioms unique
#print axioms coprime_pair
#print axioms admissible
#print axioms pair_min
#print axioms odd_pair
#print axioms pair_attained
end ExponentProducts
