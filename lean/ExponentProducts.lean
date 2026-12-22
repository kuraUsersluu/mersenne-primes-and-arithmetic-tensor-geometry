import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Ring

/-!
# Products of two exponential differences

The calculation for a prime tail works in every base a ≥ 2. The same
gcd calculation also handles the three given exponents in base two.
-/

namespace ExponentProducts

def M (a i : ℕ) := a ^ i - 1
def F (a n : ℕ) := M a (n-1) * M a (n+1)

variable {a b c d i j k l n p m N : ℕ}

theorem gcd_M (a i j : ℕ) : (M a i).gcd (M a j) = M a (i.gcd j) :=
  Nat.pow_sub_one_gcd_pow_sub_one a i j

theorem dvd_M (a : ℕ) (h : i ∣ j) : M a i ∣ M a j := by
  rw [← Nat.gcd_eq_left_iff_dvd, gcd_M, Nat.gcd_eq_left h]

private theorem dist (a b c : ℕ) :
    (a.lcm b).gcd c = (a.gcd c).lcm (b.gcd c) := by
  by_cases ha : a = 0
  · simp [ha, Nat.lcm_eq_left (Nat.gcd_dvd_right _ _)]
  by_cases hb : b = 0
  · simp [hb, Nat.lcm_eq_right (Nat.gcd_dvd_right _ _)]
  by_cases hc : c = 0
  · simp [hc]
  apply Nat.factorization_inj (Nat.gcd_ne_zero_right hc)
    (Nat.lcm_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb))
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) hc,
    Nat.factorization_lcm (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb),
    Nat.factorization_lcm ha hb, Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  ext p
  simp only [Finsupp.sup_apply, Finsupp.inf_apply, inf_sup_right]

theorem product (a : ℕ) (h : i.gcd j = 2) :
    M a i * M a j = M a 2 * (M a i).lcm (M a j) := by
  rw [← Nat.gcd_mul_lcm, gcd_M, h]

/-- The gcd of the products is computed with only four gcds of exponents. -/
theorem gcd_products (a : ℕ) (h : i.gcd j = 2) (h' : k.gcd l = 2) :
    (M a i * M a j).gcd (M a k * M a l) =
    M a 2 * (((M a (i.gcd k)).lcm (M a (i.gcd l))).lcm
      ((M a (j.gcd k)).lcm (M a (j.gcd l)))) := by
  rw [product a h, product a h', Nat.gcd_mul_left, dist, Nat.gcd_comm _ (Nat.lcm _ _),
    dist, Nat.gcd_comm (M a j) (Nat.lcm _ _), dist, Nat.gcd_comm (M a k) (M a i),
    Nat.gcd_comm (M a l) (M a i), Nat.gcd_comm (M a k) (M a j), Nat.gcd_comm (M a l) (M a j)]
  simp only [gcd_M]

private theorem even_pair (hn : 1 ≤ n) (ho : n % 2 = 1) :
    (n-1).gcd (n+1) = 2 := by
  have he : 2 ∣ n-1 := by omega
  rw [show n+1 = n-1+2 by omega, Nat.add_comm (n-1) 2,
      Nat.gcd_add_self_right, Nat.gcd_eq_right he]

theorem prime_pair (hp : p.Prime) (h : 3 < p) :
    (p-1).gcd (p+1) = 2 ∧ (4 ∣ p-1 ∨ 4 ∣ p+1) ∧ (6 ∣ p-1 ∨ 6 ∣ p+1) := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd _ hd with hh|hh <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd _ hd with hh|hh <;> omega
  refine ⟨even_pair (by omega) (by omega), by omega, ?_⟩
  have hc : Nat.Coprime 2 3 := by decide
  have he : 3 ∣ p-1 ∨ 3 ∣ p+1 := by
    by_cases hmod : p % 3 = 1
    · exact Or.inl ⟨p / 3, by omega⟩
    · exact Or.inr ⟨p / 3 + 1, by omega⟩
  rcases he with h1|h1
  · exact Or.inl (hc.mul_dvd_of_dvd_of_dvd (by omega) h1)
  · exact Or.inr (hc.mul_dvd_of_dvd_of_dvd (by omega) h1)

theorem baseline (a : ℕ) (hp : p.Prime) (h : 3 < p) : F a 5 ∣ F a p := by
  obtain ⟨hp',h4,h6⟩ := prime_pair hp h
  unfold F
  rw [product a (show (5-1:ℕ).gcd (5+1) = 2 by decide), product a hp']
  refine Nat.mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd ?_ ?_)
  · rcases h4 with hl|hr
    · exact dvd_trans (dvd_M a hl) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (dvd_M a hr) (Nat.dvd_lcm_right _ _)
  · rcases h6 with hl|hr
    · exact dvd_trans (dvd_M a hl) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (dvd_M a hr) (Nat.dvd_lcm_right _ _)

private theorem cast_M (ha : 2 ≤ a) (i : ℕ) :
    (M a i : ℤ) = (a : ℤ) ^ i - 1 := by
  have hh : 1 ≤ a ^ i := Nat.pow_pos (by omega)
  simp [M, Nat.cast_sub hh]

theorem multiply (ha : 2 ≤ a) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    F a (u*v) = a ^ (u*(v-1)) * F a u + M a (u*(v-1)) * M a (u*(v+1)) := by
  have hn : u*v = u + u*(v-1) := by
    calc
      _ = u*(1+(v-1)) := by rw [show 1+(v-1) = v by omega]
      _ = _ := by ring
  apply Nat.cast_injective (R := ℤ)
  unfold F
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, cast_M ha]
  rw [show u*v-1 = (u-1)+u*(v-1) by omega, show u*v+1 = (u+1)+u*(v-1) by omega,
    show u*(v+1) = ((u-1)+(u+1))+u*(v-1) by rw [Nat.mul_add, Nat.mul_one]; omega]
  simp only [pow_add]
  ring

#print axioms gcd_M
#print axioms dvd_M
#print axioms gcd_products
#print axioms prime_pair
#print axioms baseline
#print axioms multiply

end ExponentProducts
