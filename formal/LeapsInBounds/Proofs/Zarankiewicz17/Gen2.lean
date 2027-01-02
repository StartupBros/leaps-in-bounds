import LeapsInBounds.Proofs.Zarankiewicz17.Gen
import LeapsInBounds.Proofs.Zarankiewicz17.Search6

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! Generators for the grouped search. Nothing here is trusted. -/
namespace Karp.Gen
open Lean Elab Command

/-- Tables for the grouped search: wide signatures, four-set numbers, and places in the pool of size 6. -/
elab "groupTables " k:num ns:ident : command => do
  let k := k.getNat; let ns := (← getCurrNamespace) ++ ns.getId
  let l4 := four k
  defList (ns ++ `NW) ((List.range k).map (avoidA 64 l4)); defNat (ns ++ `oW) (packA 64 (l4.map fun _ => 1))
  let (xp, xT) := lookT 9 ((Array.range l4.size).map fun t => (2^(64*t+64) - 1, t))
  defNat (ns ++ `xp) xp; defNat (ns ++ `xT) xT
  let ps := setsOf k 6
  let pl := (Array.range ps.size).foldl (fun a i => a.set! ps[i]! i) (Array.replicate (2^k) 0)
  defNat (ns ++ `sT) (packA 9 pl)
  let num := (Array.range l4.size).foldl (fun a i => a.set! l4[i]! i) (Array.replicate (2^k) 0)
  defNat (ns ++ `qT) (packA 9 (ps.flatMap fun x => ((setsOf k 4).filter (fun T => T &&& x == T)).map (num[·]!)))

/-- The pool of rows of size 6 with their tie positions, largest key first. -/
elab "sixTables " k:num ns:ident : command => do
  let k := k.getNat; let ns := (← getCurrNamespace) ++ ns.getId
  let l4 := four k; let q := l4.size
  let hs := (setsOf k 6).reverse
  let (P,R,H,X) := poolNums (q+k-1) k (hs.map fun x => sig l4 x + 2^q * badA k x) hs
  defNat (ns ++ `sP) P; defNat (ns ++ `sR) R; defNat (ns ++ `sH) H; defNat (ns ++ `sX) X

/-- Read the decisions: 0 searches the prefix, 1 extends it, 2 drops it because a relabelling makes it smaller. -/
partial def buildSix (k n : Nat) (size rank : Array Nat) (hint : ByteArray) (p : Array Nat) (cand : List Nat) (L ti : Nat) : StateM Nat Expr := do
  match cand with
  | [] => return mkConst ``T6.stop
  | x::rest =>
    if badA k x &&& ti != 0 then return ← buildSix k n size rank hint p rest L ti
    let c := hint.get! (← get); modify (·+1)
    let pl := lit (n - rank[x]!)
    let p' := p.push x
    if c == 48 || c == 51 then return mkApp2 (mkConst ``T6.fin) pl (← buildSix k n size rank hint p rest L ti)
    if c == 50 then
      match smaller k p' 0 (Array.range k) (2^(k-1)-1) 0 [] with
      | some (rho, sg) => return mkApp4 (mkConst ``T6.wit) pl (toSw k sg.toArray (Array.range k)) (litList (rho.map fun r => p'.size - 1 - r)) (← buildSix k n size rank hint p rest L ti)
      | none => return mkConst ``T6.stop
    let ints := p.map (· &&& x)
    let c := cand.filter fun y => ints.all fun z => size[z &&& y]! ≤ 3
    let child ← buildSix k n size rank hint p' c (L-1) (ti &&& tieA k x)
    return mkApp3 (mkConst ``T6.node) pl child (← buildSix k n size rank hint p rest L ti)

/-- Define lists `name.t0`, `name.t1`, … of trees, one tree for each prefix in `name.front`. `cuts` gives the first prefix of each list. -/
elab "sixTrees " k:num name:ident cuts:num* " by " hint:str : command => do
  let k := k.getNat; let name := (← getCurrNamespace) ++ name.getId
  let get := fun (n : Name) => do
    let some v := (← getConstInfo n).value? | throwError "no value"
    let some v := v.rawNatLit? | throwError "not a number"
    return v
  let front ← get (name ++ `front); let count ← get (name ++ `count)
  let size := (Array.range (2^k)).map pop
  let six := setsOf k 6
  let rank := (Array.range six.size).foldl (fun a i => a.set! six[i]! i) (Array.replicate (2^k) 0)
  let hint := hint.getString.toUTF8
  let cuts := (cuts.map (·.getNat)).push count
  let mut at_ := 0
  let T := mkConst ``T6
  for c in [0:cuts.size-1] do
    let mut l := #[]
    for f in [cuts[c]!:cuts[c+1]!] do
      let mut code := (front >>> (160*f)) % 2^160; let mut p := #[]
      while code > 1 do p := p.push (code % 2^k); code := code / 2^k
      p := p.reverse
      if hint.get! at_ == 48 then at_ := at_ + 1; l := l.push (mkConst ``T6.all)
      else
        let mut ints := #[]
        for i in [0:p.size] do for j in [0:i] do ints := ints.push (p[i]! &&& p[j]!)
        let cand := six.toList.filter fun y => ints.all fun z => size[z &&& y]! ≤ 3
        let ti := p.foldl (fun t x => t &&& tieA k x) (2^(k-1)-1)
        let (t, s) := (buildSix k six.size size rank hint p cand (16-p.size) ti).run (at_+1)
        at_ := s; l := l.push t
    define (name ++ Name.mkSimple s!"t{c}") (mkApp (mkConst ``List [0]) T)
      (l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) T n e) (mkApp (mkConst ``List.nil [0]) T))
  logInfo m!"{name}: {at_} of {hint.size} decisions used"

/-- The prefixes that a tree leaves, in order. -/
partial def finCodes (k : Nat) (six : Array Nat) (e : Expr) (code : Nat) : Array Nat :=
  let row := fun (i : Expr) => six[six.size - i.rawNatLit?.get!]!
  match e.getAppFnArgs with
  | (``T6.wit, #[_, _, _, n]) => finCodes k six n code
  | (``T6.fin, #[i, n]) => #[code * 2^k + row i] ++ finCodes k six n code
  | (``T6.node, #[i, c, n]) => finCodes k six c (code * 2^k + row i) ++ finCodes k six n code
  | _ => #[]

/-- Collect the prefixes that the only tree in `name.t<t>` leaves as fields of `name.L<t>`, with a table `name.T<t>`
of their places modulo `name.P<t>`. Prefix number `j` belongs to part `s[j]`, and part 0 is left out. -/
elab "splitTree " k:num name:ident t:num f:num " by " s:num* : command => do
  let k := k.getNat; let name := (← getCurrNamespace) ++ name.getId
  let get := fun (n : Name) => do
    let some v := (← getConstInfo n).value? | throwError "no value"
    return v
  let some front := (← get (name ++ `front)).rawNatLit? | throwError "not a number"
  let trees ← get (name ++ Name.mkSimple s!"t{t.getNat}")
  let codes := finCodes k (setsOf k 6) trees.appFn!.appArg! ((front >>> (160*f.getNat)) % 2^160)
  let s := s.map (·.getNat)
  if s.size != codes.size then throwError "{s.size} places for {codes.size} prefixes"
  let l := ((Array.range codes.size).filter fun j => s[j]! != 0).map fun j => codes[j]!
  let (p, T) := lookT 16 (l.mapIdx fun i c => (c, i))
  defNat (name ++ Name.mkSimple s!"L{t.getNat}") (packA 160 l)
  defNat (name ++ Name.mkSimple s!"T{t.getNat}") T
  defNat (name ++ Name.mkSimple s!"P{t.getNat}") p
end Karp.Gen
end LeapsInBounds.Proofs.Zarankiewicz17
