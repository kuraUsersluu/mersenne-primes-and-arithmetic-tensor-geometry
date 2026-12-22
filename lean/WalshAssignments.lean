import WalshCounts

/-!
Existence of all the binary columns needed in the Walsh construction.
Inactive bits in an assignment are set to false. Assignment lengths,
signs and mutual disjointness follow from the recursion.
-/

namespace WalshCounts

def assignments : Bits → Bool → List Bits
  | [], neg => if neg then [] else [[]]
  | false::s, neg => (assignments s neg).map (false :: ·)
  | true::s, neg => (assignments s neg).map (false :: ·) ++
      (assignments s (!neg)).map (true :: ·)

theorem size (s : Bits) (neg : Bool) :
    (assignments s neg).length =
      if neg && (s.count true == 0) then 0 else 2^(s.count true - 1) := by
  induction s generalizing neg with
  | nil => cases neg <;> rfl
  | cons b s ih =>
    cases b with
    | false => simp [assignments, ih]
    | true =>
      cases h : s.count true with
      | zero => cases neg <;> simp [assignments, ih,h]
      | succ n => cases neg <;> simp [assignments, ih,h,Nat.pow_succ,Nat.mul_two]

theorem signs (s : Bits) (neg : Bool) :
    ∀ a ∈ assignments s neg, a.length = s.length ∧ signed s a = if neg then -1 else 1 := by
  induction s generalizing neg with
  | nil =>
    cases neg <;> simp [assignments,signed]
  | cons b s ih =>
    intro a ha
    cases b with
    | false =>
      rw [assignments, List.mem_map] at ha
      obtain ⟨t,ht,rfl⟩ := ha
      have hh := ih neg t ht
      simp [signed,hh]
    | true =>
      rw [assignments, List.mem_append,List.mem_map,List.mem_map] at ha
      rcases ha with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · have hh := ih neg t ht
        simp [signed,hh]
      · have hh := ih (!neg) t ht
        cases neg <;> simp [signed,hh]

theorem separated (s : Bits) (neg : Bool) :
    (assignments s neg).Pairwise (separate s) := by
  induction s generalizing neg with
  | nil => cases neg <;> simp [assignments]
  | cons b s ih =>
    cases b with
    | false =>
      rw [assignments, List.pairwise_map]
      simpa [separate,inside] using ih neg
    | true =>
      rw [assignments, List.pairwise_append,List.pairwise_map,List.pairwise_map]
      exact ⟨by simpa [separate,inside] using ih neg,
        by simpa [separate,inside] using ih (!neg),
        by simp [separate,inside]⟩

/-- For every admissible u there exists a binary function with the two
prescribed coefficient identities on the whole cube. -/
theorem exists_column (s : Bits) (u : Nat) (hu : u ≤ 2^(s.count true - 1)) :
    ∃ f : Bits → Int,
      (∀ y, y.length = s.length → f y = 0 ∨ f y = 1) ∧
      cube s.length (fun y => signed s y * f y) = 2^(s.length-s.count true) * (u:Int) ∧
      ∀ t : Bits, t.length = s.length → supported t s = false →
        cube s.length (fun y => signed t y * f y) = 0 := by
  let as := (assignments s false).take u
  have hlen : as.length = u := by
    unfold as
    rw [List.length_take,size]
    simp [Nat.min_eq_left hu]
  have hsgn : ∀ a ∈ as, a.length = s.length ∧ signed s a = 1 := by
    intro a ha
    exact signs s false a (List.mem_of_mem_take ha)
  refine ⟨column s as, binary s as ((separated s false).take), ?_, ?_⟩
  · rw [normalization s as hsgn, hlen]
  · exact fun t ht h => outside s t as ht (fun a ha => (hsgn a ha).1) h

#print axioms size
#print axioms signs
#print axioms separated
#print axioms exists_column
end WalshCounts
