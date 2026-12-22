import FourAdversaryData

/-!
# Failure of every strategy with four exact power sums

Both constructions begin with a fixed target multiplicity and a fixed
number of entries greater than one. The same extra ones and twos are
included in every answer while the strategy chooses its four orders.
-/

namespace FourAdversary
open PowerMoments MixedMoments FourAdversaryData

private def add (a w : Nat) (xs : Data) : Data := (0,a) :: (1,w) :: xs

private theorem add_moment (a w : Nat) (xs : Data) (i : Nat) :
    moment (add a w xs) i = a + (w*2^i + moment xs i) := by
  simp [add, moment]

private theorem add_ones (a w : Nat) (xs : Data) :
    ones (add a w xs) = a + ones xs := by
  simp [add, ones]

private theorem repeat_replies (s : Strategy) (xs ys : Data)
    (i j k l : Fin 7) (hi : s.first = i)
    (hj : s.second (moment xs (order i)) = j)
    (hk : s.third (moment xs (order i)) (moment xs (order j)) = k)
    (hl : s.fourth (moment xs (order i)) (moment xs (order j)) (moment xs (order k)) = l)
    (ha : moment xs (order i) = moment ys (order i))
    (hb : moment xs (order j) = moment ys (order j))
    (hc : moment xs (order k) = moment ys (order k))
    (hd : moment xs (order l) = moment ys (order l)) :
    replies s xs = replies s ys := by
  unfold order at *
  unfold replies
  dsimp only
  rw [hi, ← ha, hj, ← hb, hk, ← hc, hl, ← hd]

private theorem failure (twice : Bool) (s : Strategy) (N t : Nat)
    (ht : target twice ≤ t) (hn : t + room twice ≤ N) :
    ∃ xs ys : Data, moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧
      ones xs % 36 = ones ys % 36 ∧ replies s xs = replies s ys := by
  let u := t - target twice
  let w := N - (t + room twice)
  let i := s.first
  let a := moment (add u w (left twice i i i)) (order i)
  let j := s.second a
  let b := moment (add u w (left twice i j j)) (order j)
  let k := s.third a b
  let xs := add u w (left twice i j k)
  let l := s.fourth a b (moment xs (order k))
  let ys := add u w (right twice i j k l)
  obtain ⟨sx,sy,ox,oy,hr,hi,hj,hk,hl⟩ := observations twice i j k l
  have ha : moment xs (order i) = a := by
    unfold xs a
    rw [add_moment, add_moment, (before twice i j k).1]
  have hb : moment xs (order j) = b := by
    unfold xs b
    rw [add_moment, add_moment, (before twice i j k).2]
  refine ⟨xs,ys,?_,?_,?_,?_,?_,?_⟩
  · rw [add_moment,sx,Nat.pow_zero,Nat.mul_one]
    unfold u w
    omega
  · rw [add_moment,sy,Nat.pow_zero,Nat.mul_one]
    unfold u w
    omega
  · rw [add_ones,ox]
    exact Nat.sub_add_cancel ht
  · rw [add_ones]
    unfold u
    omega
  · rw [add_ones,add_ones,Nat.add_mod u _ 36, Nat.add_mod u (ones (right _ _ _ _ _)) 36, hr]
  · exact repeat_replies s xs ys i j k l rfl
      (by rw [ha]) (by rw [ha,hb]) (by rw [ha,hb])
      (by rw [add_moment,add_moment,hi]) (by rw [add_moment,add_moment,hj])
      (by rw [add_moment,add_moment,hk]) (by rw [add_moment,add_moment,hl])

/-- With at least D ones in the target, 360754 further entries suffice
for a pair giving different decisions on the same four replies. -/
theorem first (s : Strategy) (N t : Nat) (ht : 37748736 ≤ t) (hn : t + 360754 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧
      ones xs % 36 = ones ys % 36 ∧ replies s xs = replies s ys :=
  failure false s N t ht hn

/-- With at least 2D ones in the target, 348626 further entries suffice. -/
theorem second (s : Strategy) (N t : Nat) (ht : 75497472 ≤ t) (hn : t + 348626 ≤ N) :
    ∃ xs ys : List (Nat × Nat),
      moment xs 0 = N ∧ moment ys 0 = N ∧
      ones xs = t ∧ ones ys < t ∧
      ones xs % 36 = ones ys % 36 ∧ replies s xs = replies s ys :=
  failure true s N t ht hn

#print axioms first
#print axioms second
end FourAdversary
