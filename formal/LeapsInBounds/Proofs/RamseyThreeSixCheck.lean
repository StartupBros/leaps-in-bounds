import LeapsInBounds.Proofs.RamseyThreeSixCov
import LeapsInBounds.Proofs.RamseyPointsPack

/-!
# A fast check of three-color certificates on six points

The items for the 66 representatives of the base are held in a tree, `IT`; for each of them the 81
rows of its table of values, in another, `TT`. `blockOk` checks a table against its items, `repOk`
adds up the values on one coloring of six points. `six_good` says that together they prove the bound.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-! ### Fixed tables -/

/-- `ρ ↦ j + 1` for the `j`-th representative on four points, 0 for the other codes. -/
def baseNo (ρ : ℕ) : ℕ := (threeReps4.idxOf ρ + 1) % 67

open Lean in
elab "ords% " : term => return toExpr ords

/-- The 24 orders of the base. -/
def ordLit : List (List ℕ) := ords%

lemma ordLit_eq : ordLit = ords := by decide +kernel

open Lean in
elab "baseNos% " : term => return treeE (mkConst ``Nat) (fun i => mkRawNatLit (baseNo i)) 729

set_option maxRecDepth 100000 in
def baseNos : Tree ℕ := baseNos%

set_option maxRecDepth 100000 in
lemma baseNos_ok : allFrom (fun ρ => Nat.beq (baseNos.get 0 ρ) (baseNo ρ)) 0 729 = true := by
  decide +kernel

/-- The orders `s` that turn `ρ` into a representative, with its number plus 1. -/
noncomputable def hitList (f : ℕ → ℕ) (ρ : ℕ) : ℕ → List (List ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | i, s :: l => force (f (pRoot s ρ)) fun j =>
    force (i + 1) fun i' => if j = 0 then hitList f ρ i' l else (i, j) :: hitList f ρ i' l

open Lean in
elab "hits% " : term => do
  let d := (Array.range 729).map baseNo
  return treeE (toTypeExpr (List (ℕ × ℕ))) (fun ρ => toExpr (ords.zipIdx.filterMap fun (s, i) =>
    let j := d[pRoot s ρ]!
    if j = 0 then none else some (i, j))) 729

open Lean in
elab "pats% " : term => do
  let d := ords.toArray.map fun s => (List.range 81).foldr (fun p a => a * 256 + pPat s p) 0
  return treeE (mkConst ``Nat) (fun i => mkRawNatLit d[i]!) 24

set_option maxRecDepth 100000 in
def hits : Tree (List (ℕ × ℕ)) := hits%

def pats : Tree ℕ := pats%

lemma baseNo_ok : ∀ ρ, baseNo ρ ≠ 0 → threeReps4.getD (baseNo ρ - 1) 0 = ρ ∧ baseNo ρ - 1 < 66 := by
  intro ρ h
  have hl : threeReps4.length = 66 := by decide
  have h1 := List.idxOf_le_length (a := ρ) (l := threeReps4)
  rw [baseNo] at h ⊢
  have h2 : threeReps4.idxOf ρ < threeReps4.length := by
    rcases Nat.lt_or_ge (threeReps4.idxOf ρ) threeReps4.length with h2 | h2
    · exact h2
    · have : threeReps4.idxOf ρ = 66 := by omega
      rw [this] at h
      exact absurd rfl h
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
  exact ⟨by simp [h2], by omega⟩

/-! ### Items and tables -/

/-- The items for the base `ρ`. -/
noncomputable def itsOf (IT : Tree (List Item)) (ρ : ℕ) : List Item :=
  if baseNo ρ = 0 then [] else IT.get [] (baseNo ρ - 1)

section Defs
variable (k : Fin 3 → ℕ) (n : ℕ) (U : (Fin 3 → ℕ) → ℕ)

/-- The rows in `T` are those of the numbers of the block. -/
noncomputable def blockOk (ρ : ℕ) (l : List Item) (T : Tree ℕ) : Bool :=
  Block.ok 3 4 k n U (2 ^ ρ) ⟨ρ, l⟩ && withTab 3 4 k n U (fun t => match t with
    | [(_, N)] => allFrom (fun q => Nat.beq (T.get 0 q) ((N >>> (10368 * q)) % 2 ^ 10368)) 0 81
    | _ => false) [⟨ρ, l⟩]

/-- Adds the values at the patterns `pu / 8`, `pw / 8`, for the orders in the list. -/
noncomputable def addHits (TT : Tree (Tree ℕ)) (pu pw : ℕ) (g : ℕ → ℕ → Bool) (l : List (ℕ × ℕ)) :
    ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) g (fun h _ ih s c =>
    force (pats.get 0 h.1) fun a =>
    force (((TT.get .nil (h.2 - 1)).get 0 ((a >>> pw) % 256) >>> (128 * ((a >>> pu) % 256))) % 2 ^ 128)
      fun x => force (s + x) fun s => force (c + 2 ^ 127) fun c => ih s c) l

/-- Adds the values for the first `n` indices packed in `V`. -/
noncomputable def total6 (TT : Tree (Tree ℕ)) (V m : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun s c => Nat.blt s c) (fun j ih s c =>
    force ((V >>> (24 * j)) % 2 ^ 24) fun i => force (8 * (i % 81)) fun pu =>
    force (8 * (i / 81 % 81)) fun pw => addHits TT pu pw ih (hits.get [] (i / 6561)) s c) m

end Defs

/-! ### The indices of the 15 bases -/

/-- Numbers below `2 ^ 24`, packed. -/
def pack24 : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ 24 * pack24 l

/-- The bases with two further points, as lists. -/
def baseList : List (List ℕ) := bases.map fun a => a.1 :: a.2.1 :: a.2.2

/-- The packed indices of a coloring with one pair of color 1. -/
def unit24 (e : ℕ) : ℕ := pack24 (baseList.map (idx 3 4 fun i j => if eno i j = e then 1 else 0))

open Lean in
elab "units24% " : term => return toExpr ((List.range' 0 16).map unit24)

def units24 : List ℕ := units24%

set_option maxRecDepth 100000 in
lemma units24_eq : units24 = (List.range' 0 16).map unit24 := by decide +kernel

/-- Is the sum negative on the coloring `m`, or does `m` have a forbidden clique? -/
noncomputable def repOk (k : Fin 3 → ℕ) (TT : Tree (Tree ℕ)) (m : ℕ) : Bool :=
  force m fun m => (force (comb 3 m units24 0) fun V => total6 TT V 15 0 0) || forbidden 3 6 k m

end LeapsInBounds.Proofs.RamseyPoints
