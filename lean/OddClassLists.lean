import OddClass

/-!
# All pairs of unit input lists at equality

Each list differs from the same list of nodal products by multiplication
by a fixed unit of R and a separate nonzero scalar in each column.
These changes can all be absorbed into the output map, which is unique
for each given pair of input lists.
-/

namespace OddMultiplication

open Module

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  {x y : Option (Fin n) → R} {D E : Option (Fin n) → R →ₗ[K] K}

private noncomputable def normalizeAt
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    {a b : R} (ha : x none * a = 1) (hb : y none * b = 1) :
    Normalized K R n where
  x i := x i * a
  y i := y i * b
  D k := (D k).comp (LinearMap.mul K R (x none * y none))
  x₀ := ha
  y₀ := hb
  diag i j k := by
    change D k (x none * y none * (x i * a * (y j * b))) = _
    rw [mul_mul_mul_comm (x i) a, mul_comm (x i * y j),
      ← mul_assoc, mul_mul_mul_comm (x none), ha, hb, one_mul, one_mul, h]

private theorem rescale {z : Option (Fin n) → R} {u v : R}
    (h : ∀ i j k, D k (z i * z j) = if i = j ∧ j = k then 1 else 0)
    (hp : ∀ i, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ x i * u = a • z i ∧ y i * v = b • z i) :
    ∃ E : Option (Fin n) → R →ₗ[K] K, ∀ i j k,
      E k (x i * y j) = if i = j ∧ j = k then 1 else 0 := by
  choose a b hab using hp
  refine ⟨fun k => (a k * b k)⁻¹ • (D k).comp (LinearMap.mul K R (u * v)), ?_⟩
  intro i j k
  change (a k * b k)⁻¹ * D k (u * v * (x i * y j)) = _
  rw [mul_comm (u * v), mul_mul_mul_comm, (hab i).2.2.1, (hab j).2.2.2,
    smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [mul_one, inv_mul_cancel₀ (mul_ne_zero (hab _).1 (hab _).2.1)]
  · rw [mul_zero, mul_zero, mul_zero]

variable [FiniteDimensional K R]

/-- Proportionality in the original coordinates only needs the two
distinguished inputs to be units. -/
theorem input_proportional (hd : finrank K R = 2 * n + 1)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (hx : IsUnit (x none)) (hy : IsUnit (y none)) (i : Option (Fin n)) :
    ∃ c : K, c ≠ 0 ∧ y i * x none = c • (x i * y none) := by
  cases i with
  | none => exact ⟨1,one_ne_zero,by rw [one_smul,mul_comm]⟩
  | some i =>
    obtain ⟨a,ha⟩ := hx.exists_right_inv
    obtain ⟨b,hb⟩ := hy.exists_right_inv
    obtain ⟨c,hc,he⟩ := (normalizeAt h ha hb).proportional hd i
    change y i * b = c • (x i * a) at he
    have hp := congrArg (fun w => w * (x none * y none)) he
    dsimp only at hp
    rw [mul_mul_mul_comm (y i), mul_comm b, hb, mul_one, smul_mul_assoc,
      mul_comm (x none) (y none), mul_mul_mul_comm (x i), mul_comm a, ha, mul_one] at hp
    exact ⟨c,hc,hp⟩

/-- Unit entries in the first list and one distinguished unit in the
second force every entry of the second list to be a unit. -/
theorem second_units (hd : finrank K R = 2 * n + 1)
    (h : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (hx : ∀ i, IsUnit (x i)) (hy : IsUnit (y none)) (i : Option (Fin n)) :
    IsUnit (y i) := by
  obtain ⟨c,hc,he⟩ := input_proportional hd h (hx none) hy i
  apply isUnit_of_mul_isUnit_left (y := x none)
  rw [he, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K R)).mul ((hx i).mul hy)

/-- Uniqueness of the output functionals for the original lists. -/
theorem output_unique (hd : finrank K R = 2 * n + 1)
    (hD : ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (hE : ∀ i j k, E k (x i * y j) = if i = j ∧ j = k then 1 else 0)
    (hx : IsUnit (x none)) (hy : IsUnit (y none)) : E = D := by
  obtain ⟨a,ha⟩ := hx.exists_right_inv
  obtain ⟨b,hb⟩ := hy.exists_right_inv
  let A := normalizeAt hD ha hb
  let B := normalizeAt hE ha hb
  have he : B.D = A.D := A.output_unique hd B.diag
  obtain ⟨u,hu⟩ := (hx.mul hy).exists_right_inv
  funext k
  ext z
  have hz : B.D k (u * z) = A.D k (u * z) := by rw [he]
  change E k (x none * y none * (u * z)) = D k (x none * y none * (u * z)) at hz
  rwa [← mul_assoc, hu, one_mul] at hz

private theorem Normalized.nodal_lists (A : Normalized K R n) (hd : finrank K R = 2 * n + 1)
    (hx : ∀ i : Fin n, IsUnit (A.x i)) :
    ∃ (θ : R) (ξ : Fin n ↪ K), Algebra.adjoin K ({θ} : Set R) = ⊤ ∧
      (∀ i, IsUnit (θ - algebraMap K R (ξ i))) ∧
      ∀ i, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
        A.x i * nodalColumn θ ξ none = a • nodalColumn θ ξ i ∧
        A.y i * nodalColumn θ ξ none = b • nodalColumn θ ξ i := by
  obtain ⟨θ,ξ,c,hθ,he⟩ := A.unit_parameters hd hx
  refine ⟨θ,ξ,hθ,fun i => (he i).1,?_⟩
  intro i
  cases i with
  | none => exact ⟨1,1,one_ne_zero,one_ne_zero,by rw [A.x₀,one_mul,one_smul],
      by rw [A.y₀,one_mul,one_smul]⟩
  | some i =>
    obtain ⟨d,hd',hy⟩ := A.proportional hd i
    have hp : A.x i * nodalColumn θ ξ none = c i • nodalColumn θ ξ i := by
      rw [← nodalColumn_mul θ ξ i, mul_comm (nodalColumn θ ξ i),
        ← mul_assoc, (he i).2.2, Algebra.smul_def]
    refine ⟨c i,d * c i,(he i).2.1,mul_ne_zero hd' (he i).2.1,hp,?_⟩
    rw [hy, smul_mul_assoc, hp, mul_smul]

/-- A pair of lists occurs in a unit diagonal exactly when it can be
obtained from a common list of nodal products by the indicated scalings. -/
theorem unit_lists_iff (hd : finrank K R = 2 * n + 1) (x y : Option (Fin n) → R) :
    ((∀ i, IsUnit (x i)) ∧ (∀ i, IsUnit (y i)) ∧
      ∃ D : Option (Fin n) → R →ₗ[K] K, ∀ i j k,
        D k (x i * y j) = if i = j ∧ j = k then 1 else 0) ↔
    ∃ (θ : R) (ξ : Fin n ↪ K) (u v : R), Algebra.adjoin K ({θ} : Set R) = ⊤ ∧
      (∀ i, IsUnit (θ - algebraMap K R (ξ i))) ∧ IsUnit u ∧ IsUnit v ∧
      ∀ i, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
        x i * u = a • nodalColumn θ ξ i ∧ y i * v = b • nodalColumn θ ξ i := by
  constructor
  · rintro ⟨hx,hy,D,h⟩
    obtain ⟨a,ha⟩ := (hx none).exists_right_inv
    obtain ⟨b,hb⟩ := (hy none).exists_right_inv
    have hua := IsUnit.of_mul_eq_one_right _ ha
    have hub := IsUnit.of_mul_eq_one_right _ hb
    let A := normalizeAt h ha hb
    obtain ⟨θ,ξ,hθ,hu,hp⟩ := A.nodal_lists hd (fun i => (hx i).mul hua)
    let w := nodalColumn θ ξ none
    have hw : IsUnit w := nodalColumn_unit hu none
    refine ⟨θ,ξ,a * w,b * w,hθ,hu,hua.mul hw,hub.mul hw,?_⟩
    intro i
    rw [← mul_assoc, ← mul_assoc]
    exact hp i
  · rintro ⟨θ,ξ,u,v,hθ,hu,_,_,hp⟩
    obtain ⟨D,hD⟩ := nodal_diagonal hθ (by omega : 2 * n < finrank K R) ξ
    refine ⟨?_,?_,rescale hD hp⟩
    · intro i
      obtain ⟨a,_,ha,_,h,_⟩ := hp i
      apply isUnit_of_mul_isUnit_left (y := u)
      rw [h, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K R)).mul (nodalColumn_unit hu i)
    · intro i
      obtain ⟨_,b,_,hb,_,h⟩ := hp i
      apply isUnit_of_mul_isUnit_left (y := v)
      rw [h, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr hb).map (algebraMap K R)).mul (nodalColumn_unit hu i)

#print axioms input_proportional
#print axioms second_units
#print axioms output_unique
#print axioms unit_lists_iff

end OddMultiplication
