import Std

/-!
Two levels of congruences for the fixed query construction.
The global sum is the linear coefficient of the product of s i + B i * T.
The entries B i can be negative. All moduli are natural numbers.
-/
namespace PairedResidues

def modulus (s : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i::is => s i * modulus s is

def globalSum (s : Nat → Nat) (B : Nat → Int) : List Nat → Int
  | [] => 0
  | i::is => B i * (modulus s is:Int) + (s i:Int) * globalSum s B is

def pair (P Q : Nat) (B : Nat → Int) (i j : Nat) :=
  (Q:Int) * B i + (P:Int) * B j

private theorem cancel {P Q : Nat} {u : Int} (hc : Nat.Coprime P Q)
    (h : (P:Int) ∣ (Q:Int)*u) : (P:Int) ∣ u := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact hc.dvd_of_dvd_mul_left h

theorem pair_dvd {P Q i j : Nat} {B C : Nat → Int} (hc : Nat.Coprime P Q)
    (hp : pair P Q B i j = pair P Q C i j) : (P:Int) ∣ B i-C i := by
  apply cancel hc
  refine ⟨C j-B j, ?_⟩
  unfold pair at hp
  rw [Int.mul_sub,Int.mul_sub]
  omega

private theorem member_dvd {s : Nat → Nat} {i : Nat} {is : List Nat}
    (hi : i ∈ is) : (s i:Int) ∣ (modulus s is:Int) := by
  rw [Int.natCast_dvd_natCast]
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rw [modulus]
    rcases List.mem_cons.mp hi with h|h
    · rw [h];exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

private theorem coprime_prod {s : Nat → Nat} {i : Nat} {is : List Nat}
    (hc : ∀ j ∈ is, (s i).Coprime (s j)) : (s i).Coprime (modulus s is) := by
  induction is with
  | nil => exact Nat.coprime_one_right _
  | cons j is ih =>
    rw [modulus]
    exact (hc _ (by simp)).mul_right (ih (fun k hk => hc k (by simp [hk])))

theorem global_dvd {s : Nat → Nat} {i : Nat} {is : List Nat} {B C : Nat → Int}
    (hn : is.Nodup) (hi : i ∈ is)
    (hc : ∀ j ∈ is, i ≠ j → (s i).Coprime (s j))
    (hd : (s i:Int) ∣ globalSum s B is - globalSum s C is) :
    (s i:Int) ∣ B i-C i := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rw [List.nodup_cons] at hn
    rw [globalSum,globalSum] at hd
    have he : B j * (modulus s is:Int) + (s j:Int) * globalSum s B is -
        (C j * (modulus s is:Int) + (s j:Int) * globalSum s C is) =
        (modulus s is:Int) * (B j-C j) + (s j:Int) * (globalSum s B is - globalSum s C is) := by
      grind
    rw [he] at hd
    by_cases h : i=j
    · subst j
      have htail : (s i).Coprime (modulus s is) := coprime_prod
        (fun j hj => hc j (by simp [hj]) (by rintro rfl; exact hn.1 hj))
      apply cancel htail
      have ht := Int.dvd_sub hd (Int.dvd_mul_right (s i:Int)
        (globalSum s B is - globalSum s C is))
      rwa [Int.add_sub_cancel] at ht
    · have hj := (List.mem_cons.mp hi).resolve_left h
      apply ih hn.2 hj (fun k hk => hc k (by simp [hk]))
      apply cancel (hc j (by simp) h)
      have ht := Int.dvd_sub hd (Int.dvd_mul_of_dvd_left (member_dvd (s:=s) hj)
        (c:=B j-C j))
      rw [Int.add_comm, Int.add_sub_cancel] at ht
      exact ht

/-- Equality of the two recorded integers implies equality modulo P*s_i.
Swapping i,j and P,Q gives the conclusion for the other member of the pair. -/
theorem recover {P Q i j : Nat} {s : Nat → Nat} {is : List Nat} {B C : Nat → Int}
    (hn : is.Nodup) (hi : i ∈ is)
    (hc : ∀ k ∈ is, i ≠ k → (s i).Coprime (s k))
    (hP : P.Coprime (s i)) (hQ : P.Coprime Q)
    (hp : pair P Q B i j = pair P Q C i j)
    (hg : globalSum s B is = globalSum s C is) :
    B i % ((P*s i:Nat):Int) = C i % ((P*s i:Nat):Int) := by
  have hd := pair_dvd hQ hp
  have hs := global_dvd (B:=B) (C:=C) hn hi hc (by rw [hg, Int.sub_self]; exact Int.dvd_zero _)
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd hs
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact hP.mul_dvd_of_dvd_of_dvd hd hs

#print axioms pair_dvd
#print axioms global_dvd
#print axioms recover
end PairedResidues
