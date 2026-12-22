import AnchorBinomial

/-!
# From a logarithmic error term to the subrank rate

The degree is positive eventually. Nonnegativity of the quotient gives
the lower bound needed for the real limsup, including when q vanishes.
-/

namespace BinaryAnchor

open Filter Topology

theorem rate_limit (q : ℕ → ℕ) (α : ℝ) (ha : 0 ≤ α)
    (h : ∀ d : ℕ, 1 ≤ d →
      (2+α)*(q d : ℝ) ≤ (d:ℝ)+2*Real.log (d:ℝ)/Real.log 2+3+2*α) :
    Filter.limsup (fun d : ℕ => (q d : ℝ)/(d:ℝ)) Filter.atTop ≤ 1/(2+α) := by
  have ht : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun d : ℕ => Real.log (d:ℝ)/(d:ℝ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have hc : Tendsto (fun d : ℕ => (3+2*α)/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  let u (d : ℕ) :=
    (1 + 2 * (Real.log (d:ℝ)/(d:ℝ)) / Real.log 2 + (3+2*α)/(d:ℝ)) / (2+α)
  have hu : Tendsto u atTop (𝓝 (1/(2+α))) := by
    simpa [u] using (((hl.const_mul 2).div_const (Real.log 2) |>.const_add 1).add hc).div_const (2+α)
  have hle : (fun d : ℕ => (q d : ℝ)/(d:ℝ)) ≤ᶠ[atTop] u := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    dsimp [u]
    rw [le_div_iff₀ (show 0 < 2+α by positivity)]
    calc
      _ = (2+α)*(q d : ℝ)/(d:ℝ) := by ring
      _ ≤ ((d:ℝ)+2*Real.log (d:ℝ)/Real.log 2+3+2*α)/(d:ℝ) :=
        div_le_div_of_nonneg_right (h d hd) hd'.le
      _ = _ := by
        rw [add_div,add_div,add_div,div_self hd'.ne']
        ring
  have hb : IsCoboundedUnder (· ≤ ·) atTop (fun d : ℕ => (q d : ℝ)/(d:ℝ)) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun d => by positivity
  exact (limsup_le_limsup hle hb hu.isBoundedUnder_le).trans_eq hu.limsup_eq

#print axioms rate_limit

end BinaryAnchor
