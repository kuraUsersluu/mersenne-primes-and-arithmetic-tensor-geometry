import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The first record of a compatible target

For a finite cyclic group a character of each order dividing the group
size is constructed using a primitive complex root of unity. We take the
integer cutoff z to be the floor of the real cutoff in the paper.
-/

namespace Zhou.Candidates

/-- The lcm of the orders at most z that divide the group size m. -/
def recordLcm (m z : ℕ) : ℕ :=
  ((Finset.range (z+1)).filter (fun j => j ∣ m)).lcm id

theorem recordLcm_dvd (m z : ℕ) : recordLcm m z ∣ m :=
  Finset.lcm_dvd fun _ h => (Finset.mem_filter.mp h).2

variable {H : Type*} [CommGroup H]

private theorem order_at_generator {g : H} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (χ : H →* ℂˣ) : orderOf χ = orderOf (χ g) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [MonoidHom.eq_iff_eq_on_generator hg, MonoidHom.pow_apply, MonoidHom.one_apply]

theorem character_order_dvd (χ : H →* ℂˣ) : orderOf χ ∣ Nat.card H := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  ext x
  rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]

variable [Finite H] [IsCyclic H]

/-- There is a complex character of order j for every divisor j of |H|. -/
theorem character_exists {j : ℕ} (hj : j ∣ Nat.card H) :
    ∃ χ : H →* ℂˣ, orderOf χ = j := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have hcard := orderOf_eq_card_of_zpowers_eq_top ((Subgroup.eq_top_iff' _).mpr hg)
  have hj0 := (Nat.pos_of_dvd_of_pos hj Nat.card_pos).ne'
  have hr := (Complex.isPrimitiveRoot_exp j hj0).isUnit_unit hj0
  have hd := hr.eq_orderOf.symm.dvd.trans (hj.trans hcard.symm.dvd)
  refine ⟨monoidHomOfForallMemZpowers hg hd, ?_⟩
  rw [order_at_generator hg, monoidHomOfForallMemZpowers_apply_gen, ← hr.eq_orderOf]

/-- The kernel of a character of order j is jH in additive notation. -/
theorem character_kernel (χ : H →* ℂˣ) (x : H) :
    χ x = 1 ↔ ∃ y : H, y ^ orderOf χ = x := by
  constructor
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hg x))
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, ← order_at_generator hg]
    rintro ⟨m, rfl⟩
    exact ⟨g ^ m, by rw [← pow_mul, Nat.mul_comm]⟩
  · rintro ⟨y, rfl⟩
    rw [map_pow, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]

/-- The intersection of all kernels through order z is precisely
the image of the indicated power map, including when z = 0. -/
theorem short_characters (z : ℕ) (x : H) :
    (∀ χ : H →* ℂˣ, orderOf χ ≤ z → χ x = 1) ↔
    ∃ y : H, y ^ recordLcm (Nat.card H) z = x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hg x))
    have hl : recordLcm (Nat.card H) z ∣ n := by
      apply Finset.lcm_dvd
      intro j hj
      obtain ⟨hz, hd⟩ := Finset.mem_filter.mp hj
      obtain ⟨χ, hc⟩ := character_exists hd
      have hv := h χ (by rw [hc]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hz))
      rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, ← order_at_generator hg, hc] at hv
      exact hv
    obtain ⟨m, hm⟩ := hl
    exact ⟨g ^ m, by rw [← pow_mul, hm, Nat.mul_comm]⟩
  · rintro ⟨y, rfl⟩ χ hz
    have hd : orderOf χ ∣ recordLcm (Nat.card H) z :=
      Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hz), character_order_dvd χ⟩)
    rw [map_pow, ← MonoidHom.pow_apply, orderOf_dvd_iff_pow_eq_one.mp hd,
      MonoidHom.one_apply]

/-- Comparing two targets yields the coset in the first record. -/
theorem character_record (z : ℕ) (c c₀ : H) :
    (∀ χ : H →* ℂˣ, orderOf χ ≤ z → χ c = χ c₀) ↔
    ∃ y : H, c = c₀ * y ^ recordLcm (Nat.card H) z := by
  have he := short_characters z (c / c₀)
  simp only [map_div, div_eq_one] at he
  rw [he]
  exact exists_congr fun y => by rw [eq_div_iff_mul_eq'', eq_comm]

#print axioms recordLcm_dvd
#print axioms character_order_dvd
#print axioms character_exists
#print axioms character_kernel
#print axioms short_characters
#print axioms character_record

end Zhou.Candidates
