import CyclicTransform

/-!
# Words of nonprincipal cyclic characters

A group of order n+1 has n nonprincipal characters. A word of length d
in those characters indexes one axis of the d-th tensor power. The
frequency attached to the word is the sum of its letters modulo n+1.
We group the original summation by this sum, keeping every ordered
word as a different index in its fibre.
-/

namespace TensorFrequency.CyclicRoot
open Lean.Grind

variable {m n : Nat} {F : Type} [Field F]

/-- Residues with addition modulo n+1. -/
@[implicit_reducible] def residueGroup (n : Nat) : AddCommGroup (Fin (n+1)) where
  add_zero := Fin.add_zero
  add_comm x y := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_add, Nat.add_comm]
  add_assoc x y z := by
    apply Fin.ext
    simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  neg_add_cancel x := by
    rw [show -x + x = x + -x by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, Nat.add_comm], ← Fin.sub_eq_add_neg, Fin.sub_self]
  sub_eq_add_neg := Fin.sub_eq_add_neg

attribute [local instance] residueGroup

private theorem succ_unique (l : List (Fin n)) (h : l.Nodup) :
    (l.map Fin.succ).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Fin.succ_inj.mp eq)) h

theorem unique_range (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨x,_,he⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x he, succ_unique _ ih⟩

def alphabet (n : Nat) : Alphabet (Fin (n+1)) where
  letters := (List.finRange n).map Fin.succ
  unique := succ_unique _ (unique_range n)
  mem x := by
    rw [List.mem_map]
    constructor
    · rintro ⟨y,_,rfl⟩
      exact Fin.succ_ne_zero y
    · intro hx
      cases x using Fin.cases with
      | zero => exact False.elim (hx rfl)
      | succ x => exact ⟨x,List.mem_finRange x,rfl⟩

theorem size_alphabet (n : Nat) : (alphabet n).letters.length = n := by
  simp [alphabet]

abbrev Word (n : Nat) := List (Fin (n+1))

/-- Each entry of a list is summed once. Variables need only be
specified on the list, even if their declared types are larger. -/
def sumOn {α : Type} (l : List α) (f : α → F) : F :=
  l.foldr (fun x rest => f x + rest) 0

namespace sumOn

variable {α β : Type}

theorem nil (f : α → F) : sumOn [] f = 0 := rfl

theorem cons (x : α) (l : List α) (f : α → F) :
    sumOn (x :: l) f = f x + sumOn l f := rfl

theorem zero (l : List α) : sumOn l (fun _ => (0 : F)) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cons,ih,AddCommMonoid.add_zero]

theorem congr (l : List α) {f g : α → F} (h : ∀ x ∈ l, f x = g x) :
    sumOn l f = sumOn l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons,cons,h _ (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem add (l : List α) (f g : α → F) :
    sumOn l (fun x => f x + g x) = sumOn l f + sumOn l g := by
  induction l with
  | nil => simp only [nil, AddCommMonoid.add_zero]
  | cons x l ih => rw [cons, cons, cons, ih]; grind

theorem mul (a : F) (l : List α) (f : α → F) :
    a * sumOn l f = sumOn l (fun x => a * f x) := by
  induction l with
  | nil => exact Semiring.mul_zero a
  | cons x l ih => rw [cons,cons,Semiring.left_distrib,ih]

theorem commute (l : List α) (r : List β) (f : α → β → F) :
    sumOn l (fun x => sumOn r (f x)) = sumOn r (fun y => sumOn l (fun x => f x y)) := by
  induction l with
  | nil => simp only [nil,zero]
  | cons x l ih => simp only [cons,ih,add]

theorem select [DecidableEq α] (l : List α) (h : l.Nodup) (u : α) (hu : u ∈ l)
    (f : α → F) : sumOn l (fun x => if u = x then f x else 0) = f u := by
  induction l with
  | nil => simp at hu
  | cons x l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [cons]
    by_cases he : u = x
    · subst u
      have h0 : sumOn l (fun a => if x = a then f a else 0) = 0 := by
        refine Eq.trans ?_ (zero l)
        apply congr
        intro a ha
        exact if_neg (fun h : x = a => hn (h.symm ▸ ha))
      rw [if_pos rfl, h0, AddCommMonoid.add_zero]
    · rw [if_neg he, AddCommMonoid.zero_add, ih hd ((List.mem_cons.mp hu).resolve_left he)]

theorem append (l r : List α) (f : α → F) :
    sumOn (l ++ r) f = sumOn l f + sumOn r f := by
  induction l with
  | nil => simp only [List.nil_append,nil,AddCommMonoid.zero_add]
  | cons x l ih => rw [List.cons_append,cons,cons,ih,AddCommMonoid.add_assoc]

theorem map (l : List α) (p : α → β) (f : β → F) :
    sumOn (l.map p) f = sumOn l (fun x => f (p x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,cons,cons,ih]

theorem flatMap (l : List α) (p : α → List β) (f : β → F) :
    sumOn (l.flatMap p) f = sumOn l (fun x => sumOn (p x) f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,append,ih,cons]

theorem range (f : Fin m → F) : sumOn (List.finRange m) f = total m f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.finRange_succ, cons, map, total, ih]

theorem indexed (l : List α) (f : α → F) :
    sumOn l f = total l.length (fun j => f (l.get j)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cons, ih]; rfl

theorem words (d : Nat) (f : Word n → F) :
    sumOn ((alphabet n).words (d+1)) f =
      sumOn ((alphabet n).words d) (fun w => total n (fun u => f (u.succ :: w))) := by
  rw [Alphabet.words, flatMap]
  apply congr
  intro w _
  rw [map]
  change sumOn ((List.finRange n).map Fin.succ) _ = _
  rw [map, range]

end sumOn

#print axioms size_alphabet
#print axioms sumOn.words

/-! ## Reindexing by the sum of the letters -/

/-- A fibre consists of the ordered words with frequency u. -/
def fibre (d : Nat) (u : Fin (n+1)) : List (Word n) :=
  ((alphabet n).words d).filter (fun w => w.sum == u)

theorem fibre_length (d : Nat) (u : Fin (n+1)) :
    (fibre d u).length = (alphabet n).count d u := by
  rw [fibre, Alphabet.count, List.countP_eq_length_filter]

theorem fibre_index (d : Nat) (u : Fin (n+1)) (i : Fin (fibre d u).length) :
    ((fibre d u).get i).sum = u :=
  beq_iff_eq.mp (List.mem_filter.mp (List.get_mem (fibre d u) i)).2

private theorem sum_fibre (d : Nat) (u : Fin (n+1)) (f : Word n → F) :
    sumOn (fibre d u) f = sumOn ((alphabet n).words d) (fun w =>
      if w.sum = u then f w else 0) := by
  unfold fibre
  generalize (alphabet n).words d = l
  induction l with
  | nil => rfl
  | cons w l ih =>
    by_cases h : w.sum = u
    · simp only [List.filter_cons, beq_iff_eq, if_pos h, sumOn.cons, ih]
    · simp only [List.filter_cons, beq_iff_eq, if_neg h, sumOn.cons, ih, AddCommMonoid.zero_add]

/-- Regroup a sum over words by the total frequency. -/
theorem group_words (d : Nat) (f : Fin (n+1) → Word n → F) :
    sumOn ((alphabet n).words d) (fun w => f w.sum w) =
      total (n+1) (fun u => total (fibre d u).length (fun i => f u ((fibre d u).get i))) := by
  rw [← sumOn.range]
  have he (u : Fin (n+1)) :
      total (fibre d u).length (fun i => f u ((fibre d u).get i)) =
        sumOn ((alphabet n).words d) (fun w => if w.sum = u then f u w else 0) := by
    rw [← sumOn.indexed, sum_fibre]
  simp only [he]
  rw [sumOn.commute _ _ (fun u w => if w.sum = u then f u w else 0)]
  apply sumOn.congr
  intro w _
  exact (sumOn.select _ (unique_range _) _ (List.mem_finRange w.sum) (fun u => f u w)).symm

private theorem get_injective {α : Type} (l : List α) (h : l.Nodup)
    (i j : Fin l.length) (he : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change a = l.get j at he
        exact False.elim (ha (he.symm ▸ List.get_mem l j))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change l.get i = a at he
        exact False.elim (ha (he ▸ List.get_mem l i))
      | succ j => exact congrArg Fin.succ (ih hl i j he)

private theorem unique_index (d : Nat) (w : Word n)
    (u : Fin (n+1)) (i : Fin (fibre d u).length) (hi : (fibre d u).get i = w)
    (v : Fin (n+1)) (j : Fin (fibre d v).length) (hj : (fibre d v).get j = w)
    {β : Type} (P : (u : Fin (n+1)) → Fin (fibre d u).length → β) :
    P u i = P v j := by
  have he : u = v := (fibre_index d u i).symm.trans
    ((congrArg List.sum (hi.trans hj.symm)).trans (fibre_index d v j))
  subst v
  have h : (fibre d u).Nodup :=
    List.Pairwise.filter _ ((alphabet n).nodup_words d)
  exact congrArg (P u) (get_injective _ h i j (hi.trans hj.symm))

/-- Values prescribed independently in the frequency fibres define a
single function of the original words. -/
theorem prescribe (d : Nat) {β : Type} (defaultValue : β)
    (P : (u : Fin (n+1)) → Fin (fibre d u).length → β) :
    ∃ f : Word n → β, ∀ u i, f ((fibre d u).get i) = P u i := by
  have h (w : Word n) : ∃ b : β, ∀ u i, (fibre d u).get i = w → b = P u i := by
    by_cases he : ∃ u i, (fibre d u).get i = w
    · obtain ⟨u,i,hi⟩ := he
      exact ⟨P u i,fun v j hj => unique_index d w u i hi v j hj P⟩
    · exact ⟨defaultValue,fun u i h' => False.elim (he ⟨u,i,h'⟩)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  exact ⟨f,fun u i => hf _ u i rfl⟩

#print axioms fibre_length
#print axioms fibre_index
#print axioms group_words
#print axioms prescribe

end TensorFrequency.CyclicRoot
