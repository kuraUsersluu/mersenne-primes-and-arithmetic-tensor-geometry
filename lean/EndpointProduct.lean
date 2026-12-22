import GeneralProduct

/-!
The quotient identity with a common right endpoint. The elementary
version uses d < 2A for selected exponents d. For prime exponents d < 4A
we isolate the hypothesis taken from the rigidity theorem.
-/
namespace EndpointProduct
open ProductCount Orbit GeneralProduct QuadraticLL

theorem difference {d : Nat} (hd : 3 ≤ d) : s (d-1) - 2 = 4*(x d ^ 2 - 1) := by
  rw [show d-1=d-2+1 by omega, s, s_eq, Nat.mul_pow]
  have : 4 ≤ v (d-2)^2 := square_ge d
  unfold x
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem factorization (a n : Nat) (ha : 3 ≤ a) :
    x (a+n)^2-1 = 4^n * ((x a^2-1) * (V (List.range' a n))^2) := by
  induction n generalizing a with
  | zero => simp [V]
  | succ n ih =>
    rw [show a+(n+1)=a+1+n by omega, ih (a+1) (by omega),
      step_factor ha, List.range'_succ, V, Nat.mul_pow, Nat.pow_succ 4 n]
    ac_rfl

theorem initial_coprime {a : Nat} {es : List Nat} (ha : 3 ≤ a)
    (he : ∀ d ∈ es, a ≤ d) : (x a^2-1).Coprime (V es) := by
  induction es with
  | nil => exact Nat.coprime_one_right _
  | cons d ds ih =>
    rw [V]
    have hc := Nat.Coprime.coprime_dvd_left (previous ha (he d (by simp))) (coprime_self d)
    exact hc.mul_right (ih (fun e hm => he e (by simp [hm])))

theorem erase {d : Nat} {es : List Nat} (hd : d ∈ es) : V es = x d * V (es.erase d) := by
  induction es with
  | nil => simp at hd
  | cons e es ih =>
    by_cases h : e = d
    · rw [h, List.erase_cons_head, V]
    rw [List.erase_cons_tail (fun he => h (beq_iff_eq.mp he)), V, V,
      ih ((List.mem_cons.mp hd).resolve_left (Ne.symm h))]
    ac_rfl

theorem hits_dvd {ds es : List Nat} (hs : ∀ d ∈ ds, 3 ≤ d)
    (hn : ds.Nodup) (he : ∀ d ∈ ds, d ∈ es) :
    R (ds.filter Zhou.hit) ∣ V es := by
  induction ds generalizing es with
  | nil => exact Nat.one_dvd _
  | cons d ds ih =>
    rw [List.nodup_cons] at hn
    have hs' : ∀ i ∈ ds, 3 ≤ i := fun i hi => hs i (by simp [hi])
    have he' : ∀ i ∈ ds, i ∈ es := fun i hi => he i (by simp [hi])
    rw [List.filter_cons]
    split
    · rename_i hh
      rw [R, erase (he d (by simp))]
      apply Nat.mul_dvd_mul (term_dvd (hs d (by simp)) hh)
      apply ih hs' hn.2
      intro i hi
      exact (List.mem_erase_of_ne (show i ≠ d by rintro rfl; exact hn.1 hi)).mpr (he' i hi)
    · exact ih hs' hn.2 he'

theorem no_misses {ds es : List Nat}
    (h : ∀ d ∈ ds, Zhou.hit d = false → ∀ e ∈ es, (M d).Coprime (x e)) :
    (R (ds.filter (fun d => !Zhou.hit d))).Coprime (V es) := by
  induction ds with
  | nil => exact Nat.coprime_one_left _
  | cons d ds ih =>
    have hc := ih (fun i hi => h i (by simp [hi]))
    rw [List.filter_cons]
    split
    · rename_i hh
      simp at hh
      rw [R]
      apply Nat.Coprime.mul_left _ hc
      have he := h d (by simp) hh
      clear h hc ih
      induction es with
      | nil => exact Nat.coprime_one_right _
      | cons e es ih =>
        rw [V]
        exact (he e (by simp)).mul_right (ih (fun i hi => he i (by simp [hi])))
    · exact hc

private theorem odd_R {ds : List Nat} (hs : ∀ d ∈ ds, 3 ≤ d) : (R ds).Coprime 2 := by
  induction ds with
  | nil => exact Nat.coprime_one_left _
  | cons d ds ih =>
    rw [R]
    exact (two (hs d (by simp))).mul_left (ih (fun i hi => hs i (by simp [hi])))

theorem endpoint_product {a n : Nat} {ds : List Nat} (ha : 3 ≤ a)
    (hn : ds.Nodup) (he : ∀ d ∈ ds, a ≤ d ∧ d < a+n)
    (hm : ∀ d ∈ ds, Zhou.hit d = false → ∀ e, a ≤ e → e < a+n → (M d).Coprime (x e)) :
    Nat.gcd (R ds) (s (a+n-1)-2) =
      Nat.gcd (R ds) (s (a-1)-2) * R (ds.filter Zhou.hit) := by
  have hs : ∀ d ∈ ds, 3 ≤ d := fun d hd => Nat.le_trans ha (he d hd).1
  have hx (i : Nat) : i ∈ List.range' a n ↔ a ≤ i ∧ i < a+n := by
    rw [List.mem_range']
    constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · rintro ⟨hl,hr⟩; exact ⟨i-a,by omega,by omega⟩
  have h4 : Nat.Coprime 4 (R ds) := (odd_R hs).symm.pow_left 2
  have hc := initial_coprime (es:=List.range' a n) ha (fun i hi => ((hx i).mp hi).1)
  have hd := hits_dvd (es:=List.range' a n) hs hn (fun i hi => (hx i).mpr (he i hi))
  have hn' := no_misses (ds:=ds) (es:=List.range' a n) (fun d hi hf e hj =>
    hm d hi hf e ((hx e).mp hj).1 ((hx e).mp hj).2)
  have hg : Nat.gcd (R ds) (V (List.range' a n)^2) = R (ds.filter Zhou.hit) := by
    rw [Batch.split_R ds, (hn'.pow_right 2).gcd_mul_left_cancel]
    apply Nat.gcd_eq_left
    exact Nat.dvd_trans hd (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _)
  rw [difference (by omega : 3 ≤ a+n), difference ha, h4.gcd_mul_left_cancel_right,
      h4.gcd_mul_left_cancel_right, factorization a n ha,
      (h4.pow_left n).gcd_mul_left_cancel_right, (hc.pow_right 2).gcd_mul, hg]

theorem positive {a : Nat} (ha : 3 ≤ a) (ds : List Nat) :
    0 < Nat.gcd (R ds) (s (a-1)-2) := by
  rw [difference ha]
  exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (by decide) (by have := square_ge a; omega))

theorem exact_product {a b : Nat} {ds : List Nat} (ha : 3 ≤ a) (hab : a ≤ b) (hb : ∀ d ∈ ds, d < 2*a)
    (hn : ds.Nodup) (he : ∀ d ∈ ds, a ≤ d ∧ d ≤ b) :
    Nat.gcd (R ds) (s b-2) = Nat.gcd (R ds) (s (a-1)-2) * R (ds.filter Zhou.hit) := by
  have he' : ∀ d ∈ ds, a ≤ d ∧ d < a+(b+1-a) := fun d hd => by have := he d hd; omega
  have ht := endpoint_product ha hn he' (fun d hi hf e hl _ => by
    have hd := he d hi
    have hv := Batch.miss_coprime s rfl (fun _ => rfl) primeDivisor ha
      hd.1 (hb d hi) hl hf
    rw [s_eq] at hv
    exact Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left (x e) 2) hv)
  rwa [show a+(b+1-a)-1=b by omega] at ht

theorem quotient {a b : Nat} {ds : List Nat} (ha : 3 ≤ a) (hab : a ≤ b) (hb : ∀ d ∈ ds, d < 2*a)
    (hn : ds.Nodup) (he : ∀ d ∈ ds, a ≤ d ∧ d ≤ b) :
    Nat.gcd (R ds) (s b-2) / Nat.gcd (R ds) (s (a-1)-2) = R (ds.filter Zhou.hit) := by
  rw [exact_product ha hab hb hn he, Nat.mul_div_cancel_left _ (positive (by omega : 3 ≤ a) ds)]

/-- The external statement used for the wider interval. The two
congruences are written as divisibilities of E-1 and F+1. -/
def Niwa : Prop :=
  ∀ p E F a : Nat, PrimeArithmetic.Prime p → p%2 = 1 →
    1 < E → 1 < F → M p = E*F → p < 4*a →
    2^a ∣ E-1 → 2^a ∣ F+1 → p = 11 ∧ E = 89 ∧ F = 23

private theorem no_pair (hr : Niwa) {a p E F : Nat} (ha : 4 ≤ a)
    (hp : PrimeArithmetic.Prime p) (ho : p%2=1) (hE : 1 < E) (hF : 1 < F)
    (he : M p = E*F) (hl : p < 4*a)
    (hd : 2^a ∣ E-1) (hd' : 2^a ∣ F+1) : False := by
  have heq := (hr _ _ _ _ hp ho hE hF he hl hd hd').2.1
  have h16 := Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) hd
  rw [heq] at h16
  exact (by decide : ¬(2^4 ∣ 89-1)) h16

private theorem wider_rigid (hr : Niwa) {a p q : Nat} (ha : 4 ≤ a)
    (hp : PrimeArithmetic.Prime p) (hl : a ≤ p) (hu : p < 4*a)
    (hq : 1 < q) (hd : q ∣ M p) (hs : 2^a ∣ q-1 ∨ 2^a ∣ q+1) :
    q = M p := by
  have ho : p%2 = 1 := by
    by_cases h : 2 ∣ p
    · rcases hp.2 _ h with he | he <;> omega
    omega
  obtain ⟨c,hc⟩ := hd
  by_cases he : c=1
  · rw [he,Nat.mul_one] at hc
    exact hc.symm
  have hcm := hc
  unfold M at hcm
  have hp' : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  have h0 : c ≠ 0 := by rintro rfl; simp at hcm; omega
  have hc1 : 1 < c := by omega
  have hqc : c ≤ q*c := by simpa using Nat.mul_le_mul_right c (show 1 ≤ q by omega)
  have dx : 2^a ∣ 2^p := Nat.pow_dvd_pow _ hl
  exfalso
  rcases hs with hs | hs
  · have dc := Nat.dvd_mul_right_of_dvd hs c
    rw [Nat.sub_mul, Nat.one_mul] at dc
    have dc' := Nat.dvd_sub dx dc
    rw [show 2^p - (q*c-c) = c+1 by omega] at dc'
    exact no_pair hr ha hp ho hq hc1 hc hu hs dc'
  · have dc := Nat.dvd_mul_right_of_dvd hs c
    rw [Nat.add_mul, Nat.one_mul] at dc
    have dc' := Nat.dvd_sub dc dx
    rw [show q*c+c-2^p = c-1 by omega] at dc'
    rw [Nat.mul_comm q c] at hc
    exact no_pair hr ha hp ho hc1 hq hc hu dc' hs

private theorem wider_miss (hr : Niwa) {a p e : Nat}
    (ha : 4 ≤ a) (hp : PrimeArithmetic.Prime p) (hl : a ≤ p) (hu : p < 4*a)
    (hf : Zhou.hit p = false) (he : a ≤ e) : (M p).Coprime (x e) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hx
  by_cases h1 : c=1
  · exact h1
  have hp' : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  have h0 : c ≠ 0 := by rintro rfl; simp [M] at hc; omega
  obtain ⟨q,hq,hqc⟩ := Batch.has_prime c (by omega)
  have hqm := Nat.dvd_trans hqc hc
  have hqs : q ∣ s (e-2) := by
    rw [Orbit.s_eq]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hqc hx) _
  have hq1 := hq.1
  have hq3 : 3 < q := by
    by_cases h2 : q = 2
    · subst q
      have hh := (GeneralProduct.two (by omega : 3 ≤ p)).symm.eq_one_of_dvd hqm
      omega
    by_cases h3 : q = 3
    · subst q
      have := Nat.mod_eq_zero_of_dvd hqs
      have := (Batch.s_mod_three s rfl (fun _ => rfl) (e-2)).2
      omega
    omega
  have hpow := Nat.pow_dvd_pow 2 (show a ≤ e-2+2 by omega)
  have hEq := wider_rigid hr ha hp hl hu hq1 hqm
    ((primeDivisor hq hq3 hqs).imp (Nat.dvd_trans hpow) (Nat.dvd_trans hpow))
  have ht := (Batch.hit_prime p).mpr (hEq ▸ hq)
  rw [hf] at ht
  contradiction

theorem exact_product_of_niwa (hr : Niwa) {a b : Nat} {ds : List Nat}
    (ha : 4 ≤ a) (hab : a ≤ b) (hb : ∀ d ∈ ds, d < 4*a) (hn : ds.Nodup)
    (he : ∀ d ∈ ds, a ≤ d ∧ d ≤ b ∧ PrimeArithmetic.Prime d) :
    Nat.gcd (R ds) (s b-2) = Nat.gcd (R ds) (s (a-1)-2) * R (ds.filter Zhou.hit) := by
  have he' : ∀ d ∈ ds, a ≤ d ∧ d < a+(b+1-a) := fun d hd => by have := he d hd; omega
  have ht := endpoint_product (by omega : 3 ≤ a) hn he' (fun d hi hf e hl _ =>
    wider_miss hr ha (he d hi).2.2 (he d hi).1 (hb d hi) hf hl)
  rwa [show a+(b+1-a)-1=b by omega] at ht

theorem quotient_of_niwa (hr : Niwa) {a b : Nat} {ds : List Nat}
    (ha : 4 ≤ a) (hab : a ≤ b) (hb : ∀ d ∈ ds, d < 4*a) (hn : ds.Nodup)
    (he : ∀ d ∈ ds, a ≤ d ∧ d ≤ b ∧ PrimeArithmetic.Prime d) :
    Nat.gcd (R ds) (s b-2) / Nat.gcd (R ds) (s (a-1)-2) = R (ds.filter Zhou.hit) := by
  rw [exact_product_of_niwa hr ha hab hb hn he, Nat.mul_div_cancel_left _ (positive (by omega : 3 ≤ a) ds)]

#print axioms difference
#print axioms factorization
#print axioms hits_dvd
#print axioms no_misses
#print axioms endpoint_product
#print axioms positive
#print axioms exact_product
#print axioms exact_product_of_niwa
#print axioms quotient
#print axioms quotient_of_niwa
end EndpointProduct
