import AnchorEntropy
import AnchorSphere
import AnchorRate
import AnchorRoot
import AnchorLimit

/-!
# The finite entropy estimate and the upper limit of binary subrank

A diagonal of size n ≥ 3 can be shortened to one of size n − 1.
The resulting binary code has length n − 2. The logarithmic error
comes from the number of layers and the size of a single coset.
-/

namespace BinarySubrank

open Module BinaryAnchor Real Filter
local notation "K" => ZMod 2

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  {ρ α : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2)
  (ha : α = (1-2*ρ)^2 / 2) (he : binEntropy ρ = α * log 2)

include hp hr ha he

theorem Ordinary.entropy_estimate {n c : ℕ} (h : Ordinary L n) (hn : 3 ≤ n)
    (hd : finrank K L + 1 = 2*n+c) :
    (2+α)*(n:ℝ) ≤ (finrank K L:ℝ) + 2*log ((n:ℝ)-1)/log 2 + 3 + 2*α := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  obtain ⟨X,Y,D,hD⟩ := h
  have hm : 0 < m := by omega
  have hb := entropy_bound (c := c+2) hm hp hr ha he
    (fun k hk => maps_sphere_count X Y D hD hd k hk hm)
  have hd' : (finrank K L:ℝ) + 1 = 2*((m:ℝ)+2)+c := by exact_mod_cast hd
  push_cast at hb ⊢
  rw [show (m:ℝ)+2-1 = m+1 by ring]
  linarith only [hd',hb]

theorem subrank_entropy (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [FiniteDimensional K L] :
    (2+α)*(subrank L:ℝ) ≤ (finrank K L:ℝ) + 2*log (finrank K L:ℝ)/log 2 + 3 + 2*α := by
  have h : Ordinary L (subrank L) := subrank_greatest.1
  have hb := h.degree_bound
  unfold degreeNeeded at hb
  have hd : 1 ≤ finrank K L := finrank_pos
  have hd' : (1:ℝ) ≤ finrank K L := by exact_mod_cast hd
  have hl : 0 < log 2 := log_pos (by norm_num)
  by_cases hn : 3 ≤ subrank L
  · have hdim : finrank K L + 1 = 2*subrank L + (finrank K L + 1 - 2*subrank L) := by
      split_ifs at hb <;> omega
    have hn' : (3:ℝ) ≤ subrank L := by exact_mod_cast hn
    have hn'' : (subrank L:ℝ) ≤ finrank K L := by exact_mod_cast (show subrank L ≤ finrank K L by omega)
    have hlog := log_le_log (show (0:ℝ) < (subrank L:ℝ)-1 by linarith)
      (show (subrank L:ℝ)-1 ≤ finrank K L by linarith)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2)) hl.le
    linarith only [Ordinary.entropy_estimate hp hr ha he h hn hdim,hdiv]
  · have hn' : (subrank L:ℝ) ≤ 2 := by exact_mod_cast (show subrank L ≤ 2 by omega)
    have hα : 0 ≤ α := by rw [ha]; positivity
    have hlog : 0 ≤ 2*log (finrank K L:ℝ)/log 2 :=
      div_nonneg (mul_nonneg (by norm_num) (log_nonneg hd')) hl.le
    linarith only [mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2+α by positivity),hd',hlog]

theorem subrank_limsup :
    limsup (fun d : ℕ => (subrank (GaloisField 2 d) : ℝ)/(d:ℝ)) atTop ≤ 1/(2+α) := by
  refine rate_limit _ α (by rw [ha]; positivity) ?_
  intro d hd
  have h := subrank_entropy hp hr ha he (GaloisField 2 d)
  rwa [GaloisField.finrank 2 (by omega : d ≠ 0)] at h

omit hp hr ha he in
theorem binary_rate :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ binEntropy r = (1-2*r)^2 / 2 * log 2 ∧
      limsup (fun d : ℕ => (subrank (GaloisField 2 d) : ℝ)/(d:ℝ)) atTop ≤
        1/(2+(1-2*r)^2 / 2) := by
  obtain ⟨r,⟨h₀,h₁,h₂⟩,_⟩ := entropy_root
  exact ⟨r,h₀,h₁,h₂,subrank_limsup h₀ h₁ rfl h₂⟩

#print axioms Ordinary.entropy_estimate
#print axioms subrank_entropy
#print axioms subrank_limsup
#print axioms binary_rate

end BinarySubrank
