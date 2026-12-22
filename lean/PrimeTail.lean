import ExponentProducts

/-!
# The greatest common divisor over primes beyond a bound

Choose any prime p above N. We construct one integer n all of whose
prime divisors exceed N. For each base a, the products at p and n
already have the required gcd.
-/

namespace ExponentProducts

variable {a b i m N n p : ℕ}

theorem extend_to_products (ha : 2 ≤ a)
    (h : ∀ p, p.Prime → N < p → m ∣ F a p)
    (hn : 0 < n) (hf : ∀ p, p.Prime → p ∣ n → N < p) : m ∣ F a n := by
  revert hn hf
  induction n using Nat.recOnMul with
  | zero => intro hn; omega
  | one => simp [F,M]
  | prime p hp => exact fun _ hf => h p hp (hf p hp (dvd_refl _))
  | mul u v iu iv =>
    intro hn hf
    have hu : 0 < u := Nat.pos_of_mul_pos_right hn
    have hv : 0 < v := Nat.pos_of_mul_pos_left hn
    specialize iu hu (fun r hr hd => hf r hr (dvd_mul_of_dvd_left hd _))
    specialize iv hv (fun r hr hd => hf r hr (dvd_mul_of_dvd_right hd _))
    rw [multiply ha hu hv]
    exact dvd_add (dvd_mul_of_dvd_right iu _) (iv.trans
      (Nat.mul_dvd_mul (dvd_M a (dvd_mul_left _ _)) (dvd_M a (dvd_mul_left _ _))))

private theorem avoid_five (t : ℕ) (ht : ¬5 ∣ t) : (5+2*t^4) % 5 = 2 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have hh : t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
  rcases hh with h|h|h|h <;> rw [h]

/-- The residue 2 modulo 5 avoids all three forbidden residues 0, 1, -1. -/
theorem auxiliary (N : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ n, 5 ≤ n ∧ n % 2 = 1 ∧ (∀ q, q.Prime → q ∣ n → N < q) ∧
      ∀ i, i ∣ b → i.gcd (n-1) ∣ 4 ∧ i.gcd (n+1) ∣ 6 := by
  obtain ⟨e,t,ht,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.mul_pos (Nat.factorial_pos N) hb).ne' 5 (show (5:ℕ) ≠ 1 by decide)
  have keep : ∀ x, x ∣ N.factorial * b → ¬5 ∣ x → x ∣ t := by
    intro x hx hx5
    rw [h] at hx
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr hx5).symm.pow_right e).dvd_of_dvd_mul_left hx
  let n := 5+2*t^4
  have hn : n % 5 = 2 := avoid_five _ ht
  have ht' : n ≡ 5 [MOD t] := by
    unfold n
    exact Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right
      (dvd_pow_self _ (by decide : 4 ≠ 0)) _) |>.symm
  have hn5 : 5 ≤ n := Nat.le_add_right _ _
  refine ⟨n, hn5, by unfold n; omega, ?_, ?_⟩
  · intro q hq hd
    by_contra! hqN
    have hq5 : ¬5 ∣ q := fun h5 => by
      have := h5.trans hd
      omega
    have hd' := keep q (dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hqN) _) hq5
    have hh := (ht'.dvd_iff hd').mp hd
    rcases Nat.prime_five.eq_one_or_self_of_dvd q hh with h1 | h1
    · exact hq.ne_one h1
    · exact hq5 (by rw [h1])
  · intro i hi
    have hd := dvd_mul_of_dvd_right hi N.factorial
    have low := keep (i.gcd (n-1)) ((Nat.gcd_dvd_left _ _).trans hd)
      (fun h5 => by have := h5.trans (Nat.gcd_dvd_right _ _); omega)
    have high := keep (i.gcd (n+1)) ((Nat.gcd_dvd_left _ _).trans hd)
      (fun h5 => by have := h5.trans (Nat.gcd_dvd_right _ _); omega)
    exact ⟨((ht'.sub (show 1 ≤ n by omega) (show 1 ≤ 5 by decide) (Nat.ModEq.refl 1)).dvd_iff
      low).mp (Nat.gcd_dvd_right _ _),
      ((ht'.add (Nat.ModEq.refl 1)).dvd_iff high).mp (Nat.gcd_dvd_right _ _)⟩

/-- Divisibility in both directions specifies the gcd without an infinite fold. -/
theorem tail (ha : 2 ≤ a) (hN : 3 ≤ N) :
    (∀ p, p.Prime → N < p → m ∣ F a p) ↔ m ∣ F a 5 := by
  refine ⟨fun h => ?_, fun h p hp hlt => h.trans (baseline a hp (by omega))⟩
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes (N+1)
  obtain ⟨n,hn,ho,hf,hd⟩ := auxiliary N
    (Nat.mul_pos (show 0 < p-1 by omega) (show 0 < p+1 by omega))
  have hh := Nat.dvd_gcd (h p hp (by omega)) (extend_to_products ha h (by omega) hf)
  have hm : (n-1).gcd (n+1) = 2 := by
    rw [show n+1 = 2+(n-1) by omega, Nat.gcd_add_self_right]
    exact Nat.gcd_eq_right (by omega)
  unfold F at hh ⊢
  rw [gcd_products a (prime_pair hp (by omega)).1 hm] at hh
  rw [product a (show (5-1:ℕ).gcd (5+1) = 2 by decide)]
  apply hh.trans
  refine Nat.mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd ?_ ?_)
  all_goals
    apply Nat.lcm_dvd
    · exact (dvd_M a (hd _ (by first | exact dvd_mul_right _ _ | exact dvd_mul_left _ _)).1).trans
        (Nat.dvd_lcm_left _ _)
    · exact (dvd_M a (hd _ (by first | exact dvd_mul_right _ _ | exact dvd_mul_left _ _)).2).trans
        (Nat.dvd_lcm_right _ _)

#print axioms extend_to_products
#print axioms auxiliary
#print axioms tail
end ExponentProducts
