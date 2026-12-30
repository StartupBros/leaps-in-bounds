import LeapsInBounds.Proofs.RamseyPointsConv
import LeapsInBounds.Proofs.RamseyThreeWide

/-!
# Three colors on six points: the 25,506 representatives

The representatives and, for each way to add a point to a representative on five points, an order
that leads to one of them are computed while the file is compiled; the kernel checks every order.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

/-! ### Computation of the tables; nothing is proved about it -/

namespace SixReps

/-- The color matrix of a code on `n` points. -/
def mat (n m : ℕ) : Array (Array ℕ) := Id.run do
  let mut a := Array.replicate n (Array.replicate n 0)
  let mut m := m
  for j in [0:n] do for i in [0:j] do
    a := a.set! i (a[i]!.set! j (m % 3))
    a := a.set! j (a[j]!.set! i (m % 3))
    m := m / 3
  return a

/-- The code after reordering: place `i` gets point `s i`. -/
def recode (a : Array (Array ℕ)) (s : Array ℕ) : ℕ := Id.run do
  let mut c := 0
  let mut w := 1
  for j in [0:s.size] do for i in [0:j] do
    c := c + w * (a[s[i]!]!)[s[j]!]!
    w := w * 3
  return c

/-- The representatives, and for each representative on five points the packed orders. -/
def data : Array ℕ × Array ℕ := Id.run do
  let R := threeReps5.toArray
  let perms := ((lists 5 5).map List.toArray).toArray
  let mut five : Array (ℕ × Array ℕ) := Array.replicate 59049 (0, #[])
  let mut auts : Array (Array (Array ℕ)) := #[]
  for a in [0:R.size] do
    let x := mat 5 R[a]!
    let mut l := #[]
    for s in perms do
      let c := recode x s
      if c == R[a]! then l := l.push s
      if five[c]!.2.isEmpty then
        five := five.set! c (a, (Array.range 5).map fun i => (s.findIdx? (· == i)).getD 0)
    auts := auts.push l
  let mut place : Array ℕ := Array.replicate 46656 0
  let mut cnt := 0
  for l in lists 6 6 do
    place := place.set! (l.foldr (fun y d => d * 6 + y) 0) cnt
    cnt := cnt + 1
  let mut slot : Array ℕ := Array.replicate (R.size * 243) 0
  let mut reps : Array ℕ := #[]
  for a in [0:R.size] do for e in [0:243] do
    if slot[a * 243 + e]! == 0 then
      let m := R[a]! + 59049 * e
      let x := mat 6 m
      for v in [0:6] do
        let o := (Array.range 6).filter (· != v)
        let (a', t) := five[recode x o]!
        let ot := t.map (o[·]!)
        for s in auts[a']! do
          let so := (s.map (ot[·]!)).push v
          let mut e' := 0
          for i in [0:5] do e' := 3 * e' + (x[so[4 - i]!]!)[v]!
          let inv := (Array.range 6).map fun i => (so.findIdx? (· == i)).getD 0
          slot := slot.set! (a' * 243 + e') (reps.size * 1024 + place[inv.foldl (fun d y => d * 6 + y) 0]! + 1)
      reps := reps.push m
  return (reps, (Array.range R.size).map fun a =>
    (List.range 243).foldr (fun e d => d * 2 ^ 32 + (slot[a * 243 + e]! - 1)) 0)

end SixReps

open Lean in
elab "sixReps% " : term => do
  let d := SixReps.data.1
  return treeE (mkConst ``Nat) (fun i => mkRawNatLit d[i]!) d.size

open Lean in
elab "sixOrders% " : term => do
  let d := SixReps.data.2
  return treeE (mkConst ``Nat) (fun i => mkRawNatLit d[i]!) d.size

set_option maxRecDepth 1000000 in
def sixReps : Tree ℕ := sixReps%

set_option maxRecDepth 1000000 in
def sixOrders : Tree ℕ := sixOrders%

/-! ### Every coloring of six points has an order with a code in the list -/

/-- `f lo && ... && f (lo + n - 1)`. -/
def allFrom (f : ℕ → Bool) (lo n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih i => f i && force (i + 1) ih) n lo

lemma allFrom_succ (f : ℕ → Bool) (lo n : ℕ) :
    allFrom f lo (n + 1) = (f lo && allFrom f (lo + 1) n) :=
  congrArg (f lo && ·) (force_eq (lo + 1) fun i => allFrom f i n)

lemma allFrom_iff {f : ℕ → Bool} : ∀ {n lo : ℕ}, allFrom f lo n = true ↔ ∀ i, lo ≤ i → i < lo + n → f i = true
  | 0, lo => ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩
  | n + 1, lo => by
    rw [allFrom_succ, Bool.and_eq_true, allFrom_iff]
    constructor
    · rintro ⟨h1, h2⟩ i h3 h4
      rcases Nat.eq_or_lt_of_le h3 with rfl | h
      · exact h1
      · exact h2 i h (by omega)
    · exact fun h => ⟨h lo le_rfl (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

/-! ### Orders -/

/-- The colors of `m`, the first pair as the highest of 16 digits in base `2 ^ 32`. -/
def rev (m : ℕ) : ℕ := below (fun e => digit 3 m e * (2 ^ 32) ^ (15 - e)) 16

open Lean in
elab "orderLists% " : term => do
  let d := (lists 6 6).toArray
  return treeE (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (fun i => toExpr d[i]!) d.size

open Lean in
elab "orderCoefs% " : term => do
  let d := ((lists 6 6).map fun l => below (fun e => coef 3 l e * (2 ^ 32) ^ e) 16).toArray
  return treeE (mkConst ``Nat) (fun i => mkRawNatLit d[i]!) d.size

open Lean in
elab "revs% " : term => return treeE (mkConst ``Nat) (fun i => mkRawNatLit (rev (59049 * i))) 243

set_option maxRecDepth 100000 in
/-- The orders of six points. -/
def orderList : Tree (List ℕ) := orderLists%

set_option maxRecDepth 100000 in
/-- Their coefficients, packed in base `2 ^ 32`. -/
def orderCoef : Tree ℕ := orderCoefs%

/-- `rev` of the colors of the sixth point. -/
def revTop : Tree ℕ := revs%

noncomputable def orderOk (t : ℕ) : Bool :=
  force 0 fun _ => isOrder (orderList.get [] t) 6 &&
    ((List.range 16).all fun e => Nat.blt (coef 3 (orderList.get [] t) e) (2 ^ 23)) &&
    Nat.beq (orderCoef.get 0 t) (below (fun e => coef 3 (orderList.get [] t) e * (2 ^ 32) ^ e) 16)

/-- The coloring with `rev = R`, in the order `d % 1024`, is the representative `d / 1024`. -/
noncomputable def slotOk (R d : ℕ) : Bool :=
  force (d % 1024) fun t => force (d / 1024) fun j => Nat.blt t 720 && Nat.blt j 25506 &&
    Nat.beq ((R * orderCoef.get 0 t) >>> 480 % 2 ^ 32) (sixReps.get 0 j)

/-- All ways to add a point to the coloring `m`, whose orders are packed in `D`. -/
noncomputable def rowOk (m D : ℕ) : Bool := force (rev m) fun R =>
  allFrom (fun e => force ((D >>> (32 * e)) % 2 ^ 32) fun d => force (R + revTop.get 0 e) fun R => slotOk R d) 0 243

noncomputable def covOk (a : ℕ) : Bool :=
  force (threeReps5.getD a 0) fun m => Nat.blt m 59049 && rowOk m (sixOrders.get 0 a)

end LeapsInBounds.Proofs.RamseyPoints
