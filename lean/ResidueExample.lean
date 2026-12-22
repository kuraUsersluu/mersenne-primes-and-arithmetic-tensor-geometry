import BlockResidue
import CommonResidue

/-!
# Four prime pairs and the three block residues at modulus 29

Rows are the nine-bit integers from zero through 511. The low bit is
position 1. We verify each character coefficient on the possible
symbols of each column separately, then use additivity for every
target in the product of the four alphabets.
-/
namespace ResidueExample
open BalancedResidue BlockResidue

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Successive XOR folds give the parity of the selected bits. -/
def positive (mask row : Nat) : Bool :=
  let a := row &&& mask
  let b := a ^^^ (a >>> 8)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 2)
  (d ^^^ (d >>> 1)) % 2 == 0

/-- The five forms add the first chosen bit to each of the next five. -/
def slot (row : Nat) : Nat :=
  let n := row / 2 % 32
  if row % 2 = 0 then n else 31-n

def slots (r : Nat) : List Nat :=
  (List.range' 2 (r-1)).flatMap (fun u => List.replicate (places 29 r u) u)

def fill (r k : Nat) :=
  if r = 3 then if k < 10 then 2 else if k < 19 then 3 else 1
  else if r = 4 then if k < 21 then k/7+2 else 1
  else if k < 20 then k/5+2 else if k < 24 then 6 else 1

theorem fill_eq :
    ∀ r ∈ [3,4,6], ∀ k : Fin 32, fill r k = ((slots r)[k.val]?).getD 1 := by decide +kernel

def column (mask offset r y : Nat) :=
  if positive mask y then fill r (slot (y >>> offset)) else 1

def c89 := column 127 0 3
def c137 := column 255 0 3
def c239 := column 255 0 6
def c191 := column 508 2 4

def oneMatch (f : Nat → Nat) (u y : Nat) : Int :=
  if f y = u then 1 else 0

def response (a b : Fin 4) (c : Fin 7) (d : Fin 5) (y : Nat) : Int :=
  oneMatch c89 a y + oneMatch c137 b y + oneMatch c239 c y + oneMatch c191 d y

def walsh (s : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => walsh s f n + (if positive s n then f n else -f n)

theorem walsh_add (s : Nat) (f g : Nat → Int) (n : Nat) :
    walsh s (fun i => f i + g i) n = walsh s f n + walsh s g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walsh,walsh,walsh,ih]
    cases positive s n <;> simp <;> omega

def entry (r u : Nat) : Entry :=
  ⟨r,12/(r:Int),places 29 r u,decide (u = 0),decide (u = 1)⟩

private theorem first_column :
    ∀ a : Fin 4, walsh 127 (oneMatch c89 a) 512 = 8 * B 29 [entry 3 a] ∧
      walsh 255 (oneMatch c89 a) 512 = 0 ∧ walsh 508 (oneMatch c89 a) 512 = 0 := by
  decide +kernel

private theorem second_column :
    ∀ b : Fin 4, walsh 127 (oneMatch c137 b) 512 = 0 ∧
      walsh 255 (oneMatch c137 b) 512 = 8 * B 29 [entry 3 b] ∧
      walsh 508 (oneMatch c137 b) 512 = 0 := by
  decide +kernel

private theorem third_column :
    ∀ c : Fin 7, walsh 127 (oneMatch c239 c) 512 = 0 ∧
      walsh 255 (oneMatch c239 c) 512 = 8 * B 29 [entry 6 c] ∧
      walsh 508 (oneMatch c239 c) 512 = 0 := by
  decide +kernel

private theorem last_column :
    ∀ d : Fin 5, walsh 127 (oneMatch c191 d) 512 = 0 ∧
      walsh 255 (oneMatch c191 d) 512 = 0 ∧
      walsh 508 (oneMatch c191 d) 512 = 8 * B 29 [entry 4 d] := by
  decide +kernel

private theorem B_two (u v : Entry) : B 29 [u,v] = B 29 [u] + B 29 [v] := by
  simp [B]

/-- The uncentered sums for the three frequencies on the entire product. -/
theorem readings (a b : Fin 4) (c : Fin 7) (d : Fin 5) :
    walsh 127 (response a b c d) 512 = 8 * B 29 [entry 3 a] ∧
    walsh 255 (response a b c d) 512 = 8 * B 29 [entry 3 b,entry 6 c] ∧
    walsh 508 (response a b c d) 512 = 8 * B 29 [entry 4 d] := by
  obtain ⟨ha,hb,hc⟩ := first_column a
  obtain ⟨hd,he,hf⟩ := second_column b
  obtain ⟨hg,hh,hi⟩ := third_column c
  obtain ⟨hj,hk,hl⟩ := last_column d
  unfold response
  simp only [walsh_add, ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl, B_two]
  omega

private theorem valid_three : ∀ u : Fin 4, admissible 6 29 12 (entry 3 u) := by
  unfold admissible
  decide +kernel

private theorem valid_four : ∀ u : Fin 5, admissible 6 29 12 (entry 4 u) := by
  unfold admissible
  decide +kernel

private theorem valid_six : ∀ u : Fin 7, admissible 6 29 12 (entry 6 u) := by
  unfold admissible
  decide +kernel

/-- A distance of at most 1/12 detects the absence of zeros in each block. -/
theorem flags (a b : Fin 4) (c : Fin 7) (d : Fin 5) :
    (near 6 29 12 (B 29 [entry 3 a]) 4 ↔ a.val ≠ 0) ∧
    (near 6 29 12 (B 29 [entry 3 b,entry 6 c]) 6 ↔ b.val ≠ 0 ∧ c.val ≠ 0) ∧
    (near 6 29 12 (B 29 [entry 4 d]) 3 ↔ d.val ≠ 0) := by
  have ha := BlockResidue.exact (M := 6) (P := 29) (L := 12) (by decide)
    (by decide) (by decide) [entry 3 a]
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] using valid_three a) (by change (2 : Int)*4 ≤ 12; decide) (by simp)
  have hb := BlockResidue.exact (M := 6) (P := 29) (L := 12) (by decide)
    (by decide) (by decide) [entry 3 b,entry 6 c]
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] using And.intro (valid_three b) (valid_six c))
    (by change (2 : Int)*6 ≤ 12; decide) (by simp)
  have hd := BlockResidue.exact (M := 6) (P := 29) (L := 12) (by decide)
    (by decide) (by decide) [entry 4 d]
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] using valid_four d) (by change (2 : Int)*3 ≤ 12; decide) (by simp)
  simpa [W,entry] using And.intro ha (And.intro hb hd)

theorem middle_block :
    B 29 [entry 3 1, entry 6 1] = -43 ∧ B 29 [entry 3 1, entry 6 1] % 29 = 15 ∧
    B 29 [entry 3 1, entry 6 0] = -19 ∧ B 29 [entry 3 1, entry 6 0] % 29 = 10 := by
  decide +kernel


/-- Division is exact for every uncentered reading. -/
theorem decisions (a b : Fin 4) (c : Fin 7) (d : Fin 5) :
    (near 6 29 12 (walsh 127 (response a b c d) 512 / 8) 4 ↔ a.val ≠ 0) ∧
    (near 6 29 12 (walsh 255 (response a b c d) 512 / 8) 6 ↔ b.val ≠ 0 ∧ c.val ≠ 0) ∧
    (near 6 29 12 (walsh 508 (response a b c d) 512 / 8) 3 ↔ d.val ≠ 0) := by
  obtain ⟨ha,hb,hd⟩ := readings a b c d
  rw [ha,hb,hd]
  have cancel (x : Int) : 8*x/8 = x := by omega
  simpa only [cancel] using flags a b c d

def hits (a b c d : Nat) : Nat :=
  (if a = 0 then 1 else 0) + (if b = 0 ∨ c = 0 then 1 else 0) + (if d = 0 then 1 else 0)

def hitCounts : List Nat :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 7).flatMap fun c => (List.range 5).map fun d => hits a b c d

theorem counts : hitCounts.length = 560 ∧
    (List.range 4).map (fun h => hitCounts.count h) = [216,246,88,10] := by
  decide +kernel

/-! Integer labels for the 512 prescribed rows. -/

def residues (p q : Nat) : List Nat :=
  let values := ((List.range' 1 (q-1)).map (fun u => u^(2*p)%q)).eraseDups
  (List.range q).filter fun v => values.contains v

def representatives (p q : Nat) : List Nat :=
  (residues p q).map fun u =>
    ((List.range' 1 (q-1)).find? (fun x => x^(2*p)%q == u)).getD 0

theorem tables :
    residues 11 89 = [1,34,55,88] ∧ representatives 11 89 = [1,3,13,5] ∧
    residues 17 137 = [1,37,100,136] ∧ representatives 17 137 = [1,5,3,2] ∧
    residues 17 239 = [1,10,24,44,98,100,201] ∧ representatives 17 239 = [1,4,7,3,8,5,2] ∧
    residues 19 191 = [1,39,49,109,184] ∧ representatives 19 191 = [1,3,2,4,8] := by
  decide +kernel

def period := 89 * 137 * 239 * 191

/-- CRT lift to the unique odd representative below twice the period.
The four multipliers are the corresponding CRT idempotents. -/
def label (y : Nat) : Nat :=
  let s := 337711302 * ((representatives 11 89)[c89 y]?).getD 0 +
           235640138 * ((representatives 17 137)[c137 y]?).getD 0 +
           414537614 * ((representatives 17 239)[c239 y]?).getD 0 +
           125307461 * ((representatives 19 191)[c191 y]?).getD 0
  let t := s % period
  if t%2 = 0 then t + period else t

def represents (p q t u : Nat) : Prop :=
  0 < u ∧ (representatives p q)[u]? = some (t%q) ∧ (residues p q)[u]? = some (t^(2*p)%q)

theorem arithmetic_rows : ∀ y : Fin 512,
    0 < label y ∧ label y < 2*period ∧ label y%2 = 1 ∧
    represents 11 89 (label y) (c89 y) ∧ represents 17 137 (label y) (c137 y) ∧
    represents 17 239 (label y) (c239 y) ∧ represents 19 191 (label y) (c191 y) := by
  unfold represents
  decide +kernel

theorem distinct_labels : ((List.range 512).map label).eraseDups.length = 51 := by
  decide +kernel

#print axioms fill_eq
#print axioms walsh_add
#print axioms readings
#print axioms flags
#print axioms decisions
#print axioms middle_block
#print axioms counts
#print axioms tables
#print axioms arithmetic_rows
#print axioms distinct_labels
end ResidueExample
