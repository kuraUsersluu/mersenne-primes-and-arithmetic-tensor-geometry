import MultProductDual

/-!
# Attaining the multiplication bound on a subproduct

The inputs and output functionals live on the product over the indicated
finite set. A fixed nonzero functional on each active field converts
the output list to a third vector list. Disjoint products can also be
combined directly by restriction of the output functionals.
-/

namespace MultProduct

open Finset Module TraceSubrank

variable (K : Type) [Field K] {ι : Type} (L : ι → Type)
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- Multiplication on the product over S admits a diagonal of size
equal to the sum of the rounded half-degrees. -/
def Attained (S : Finset ι) : Prop :=
  ∃ (x y : Fin (capacity K L S) → ∀ i : S, L i)
    (D : Fin (capacity K L S) → Dual K (∀ i : S, L i)),
    ∀ i j k, D k (x i * y j) = if i = j ∧ j = k then 1 else 0

theorem attained_empty : Attained K L ∅ := by
  unfold Attained
  rw [show capacity K L ∅ = 0 by simp [capacity]]
  exact ⟨0,0,0,fun i => Fin.elim0 i⟩

/-- A one-factor product gives the usual multiplication problem on that field. -/
theorem attained_singleton (i : ι) :
    Attained K L {i} ↔
      ∃ (x y : Fin ((finrank K (L i) + 1) / 2) → L i)
        (D : Fin ((finrank K (L i) + 1) / 2) → Dual K (L i)),
        ∀ a b c, D c (x a * y b) = if a = b ∧ b = c then 1 else 0 := by
  classical
  unfold Attained
  rw [show capacity K L {i} = (finrank K (L i) + 1) / 2 by simp [capacity]]
  let s : ({i} : Finset ι) := ⟨i,mem_singleton_self i⟩
  let u := LinearMap.single K (fun j : ({i} : Finset ι) => L j) s
  let p : (∀ j : ({i} : Finset ι), L j) →ₗ[K] L i :=
    LinearMap.proj (φ := fun j : ({i} : Finset ι) => L j) s
  have hu (v : L i) : u v s = v := by
    simp only [u, LinearMap.single_apply, Pi.single_eq_same]
  have hp (w : ∀ j : ({i} : Finset ι), L j) : u (w s) = w := by
    funext j
    have hj : j = s := Subtype.ext (mem_singleton.mp j.property)
    rw [hj,hu]
  constructor
  · rintro ⟨x,y,D,h⟩
    refine ⟨fun a => x a s, fun b => y b s, fun c => (D c).comp u, ?_⟩
    intro a b c
    change D c (u ((x a * y b) s)) = _
    rw [hp,h]
  · rintro ⟨x,y,D,h⟩
    refine ⟨fun a => u (x a), fun b => u (y b), fun c => (D c).comp p, ?_⟩
    intro a b c
    change D c (u (x a) s * u (y b) s) = _
    rw [hu,hu,h]

variable {K L} {S T : Finset ι} {φ : ∀ i, L i →ₗ[K] K}

/-- Extend the two inputs and the representatives of the output functionals
by zero outside S. In the reverse direction restrict all three lists to S. -/
theorem attained_iff_diagonal [∀ i, FiniteDimensional K (L i)]
    (hφ : ∀ i ∈ S, φ i ≠ 0) :
    Attained K L S ↔ ∃ x y z : Fin (capacity K L S) → ∀ i, L i,
      MultProduct.Diagonal K L φ S x y z := by
  classical
  let ψ : ∀ i : S, L i →ₗ[K] K := fun i => φ i
  constructor
  · rintro ⟨x,y,D,h⟩
    obtain ⟨z,_,hd⟩ := multiplication (L := fun i : S => L i) ψ
      (fun i => hφ i i.property) h
    let extend (w : ∀ i : S, L i) (i : ι) : L i :=
      if hi : i ∈ S then w ⟨i,hi⟩ else 0
    have he (w : ∀ i : S, L i) (i : S) : extend w i = w i := dif_pos i.property
    refine ⟨fun a => extend (x a), fun b => extend (y b), fun c => extend (z c), ?_⟩
    intro a b c
    rw [form, ← sum_coe_sort S (fun i => φ i (extend (x a) i * extend (y b) i *
      extend (z c) i))]
    simp only [he]
    exact hd a b c
  · rintro ⟨x,y,z,h⟩
    refine ⟨fun a => project K L S (x a), fun b => project K L S (y b),
      fun c => toDual (L := fun i : S => L i) ψ (project K L S (z c)), ?_⟩
    intro a b c
    rw [toDual_apply, ← h a b c]
    exact sum_coe_sort S (fun i => φ i (x a i * y b i * z c i))

/-- Combine diagonals on disjoint sets of factors. Each input is extended
by zero on the other set. Each output reads only its own set of factors. -/
theorem Attained.union [DecidableEq ι] (hS : Attained K L S) (hT : Attained K L T)
    (hd : Disjoint S T) : Attained K L (S ∪ T) := by
  classical
  obtain ⟨x,y,D,h⟩ := hS
  obtain ⟨u,v,E,g⟩ := hT
  let I := Fin (capacity K L S)
  let J := Fin (capacity K L T)
  let U := S ∪ T
  let left : (∀ i : U, L i) →ₗ[K] (∀ i : S, L i) :=
    { toFun := fun w i => w ⟨i,mem_union_left _ i.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let right : (∀ i : U, L i) →ₗ[K] (∀ i : T, L i) :=
    { toFun := fun w i => w ⟨i,mem_union_right _ i.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let join (f : I → ∀ i : S, L i) (g : J → ∀ i : T, L i)
      (a : I ⊕ J) (i : U) : L i :=
    if hi : i.val ∈ S then Sum.elim f 0 a ⟨i,hi⟩
    else Sum.elim (0 : I → ∀ i : T, L i) g a ⟨i,(mem_union.mp i.property).resolve_left hi⟩
  have hl (a b : I ⊕ J) : left (join x u a * join y v b) =
      Sum.elim x (0 : J → ∀ i : S, L i) a * Sum.elim y 0 b := by
    funext i
    let j : U := ⟨i,mem_union_left _ i.property⟩
    change join x u a j * join y v b j = _
    simp only [join, dif_pos (show j.val ∈ S from i.property), Pi.mul_apply]
    rfl
  have hr (a b : I ⊕ J) : right (join x u a * join y v b) =
      Sum.elim (0 : I → ∀ i : T, L i) u a * Sum.elim (0 : I → ∀ i : T, L i) v b := by
    funext i
    let j : U := ⟨i,mem_union_right _ i.property⟩
    have hn : j.val ∉ S := fun hi => disjoint_left.mp hd hi i.property
    change join x u a j * join y v b j = _
    simp only [join, dif_neg hn, Pi.mul_apply]
    rfl
  let F : I ⊕ J → Dual K (∀ i : U, L i) :=
    Sum.elim (fun a => (D a).comp left) (fun b => (E b).comp right)
  have hf (a b c : I ⊕ J) :
      F c (join x u a * join y v b) = if a = b ∧ b = c then 1 else 0 := by
    cases c with
    | inl c =>
      change D c (left _) = _
      rw [hl]
      cases a <;> cases b <;> simp [h]
    | inr c =>
      change E c (right _) = _
      rw [hr]
      cases a <;> cases b <;> simp [g]
  have hc : Fintype.card (I ⊕ J) = capacity K L (S ∪ T) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact (sum_union hd).symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨join x u ∘ e, join y v ∘ e, F ∘ e, ?_⟩
  intro a b c
  simpa only [Function.comp_apply,e.injective.eq_iff] using hf (e a) (e b) (e c)

#print axioms attained_empty
#print axioms attained_singleton
#print axioms attained_iff_diagonal
#print axioms Attained.union

end MultProduct
