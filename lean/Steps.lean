import Fold

namespace Steps
open Early Zhou

theorem start {p : Nat} (hp : 3 ≤ p) : residue (M p) 0 = 4 :=
  (Fold.iter_start hp 0).symm

/-- p is a literal. n iterations checked by kernel reduction suffice for the block. -/
theorem finish {p x : Nat} {b : Bool} (hp : 3 ≤ p)
    (h : residue (M p) (p-2) = x) (hx : (x == 0) = b) :
    hit p = b := by
  rw [hit_eq_test hp, test, h, hx]

#print axioms start
#print axioms finish
end Steps

