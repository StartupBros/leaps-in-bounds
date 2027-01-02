import LeapsInBounds.Proofs.Zarankiewicz17.Search
import Lean

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! Generators for tables and search trees. Nothing here is trusted: the kernel checks the results. -/
namespace Karp.Gen
open Lean Elab Command

def pop (x : Nat) : Nat := Id.run do
  let mut n := 0; let mut x := x
  while x != 0 do n := n + x % 2; x := x / 2
  return n

def packA (B : Nat) (l : Array Nat) : Nat := Id.run do
  -- balanced joining keeps this fast for long lists
  let mut cur := l; let mut b := B
  if l.isEmpty then return 0
  while cur.size > 1 do
    let mut nxt := #[]
    for i in [0:(cur.size+1)/2] do
      nxt := nxt.push (cur[2*i]! + (cur.getD (2*i+1) 0) <<< b)
    cur := nxt; b := 2*b
  return cur[0]!

def setsOf (k s : Nat) : Array Nat := (Array.range (2^k)).filter fun x => pop x == s
/-- Scrambled order, so that the low bits of signatures differ (they feed the kernel's hash). -/
def four (k : Nat) : Array Nat := (setsOf k 4).qsort fun a b =>
  let h := fun a => (a*2654435761+12345)*(a+77) % 4294967291
  h a < h b
def sig (l : Array Nat) (x : Nat) : Nat := packA 1 (l.map fun T => if T &&& x == T then 1 else 0)
def avoidA (w : Nat) (l : Array Nat) (j : Nat) : Nat := packA w (l.map fun T => if T.testBit j then 0 else 1)

def heavy (k : Nat) : Array Nat := Id.run do
  let mut r := #[]
  for s in [7:k+1] do r := r ++ (setsOf k s).reverse
  return r
def badA (k x : Nat) : Nat := (x >>> 1) &&& (2^k - 1 - x)
def tieA (k x : Nat) : Nat := (2^(k-1) - 1) - ((x ^^^ (x >>> 1)) % 2^(k-1))

def lit (n : Nat) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
def litList (l : List Nat) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) natT (lit n) e) (mkApp (mkConst ``List.nil [0]) natT)
def poolE (P R H X n : Nat) : Expr := mkAppN (mkConst ``Pool.mk) #[lit n, lit P, lit R, lit H, lit X]

def define (name : Name) (type value : Expr) : CommandElabM Unit := liftCoreM do
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
def defNat (name : Name) (n : Nat) : CommandElabM Unit := define name natT (lit n)
def listT : Expr := mkApp (mkConst ``List [0]) natT
def defList (name : Name) (l : List Nat) : CommandElabM Unit := define name listT (litList l)

/-- P, R, H, X of a pool. -/
def poolNums (q k : Nat) (fields ps : Array Nat) : Nat × Nat × Nat × Nat :=
  let R := 2^(q+1) * packA (q+1) (ps.map fun _ => 1)
  (2^(q+1) * packA (q+1) fields, R, R * 2^q, 2^k * packA k ps)

/-- Lookup table: entry `key mod p` holds the value. Returns `p` and the table. -/
partial def lookT (e : Nat) (l : Array (Nat × Nat)) (p : Nat := l.size) : Nat × Nat := Id.run do
  let mut t : Array (Option Nat) := Array.replicate p none
  for (key, v) in l do
    let r := key % p
    if t[r]!.isSome then return lookT e l (p+1)
    t := t.set! r (some v)
  return (p, packA e (t.map (·.getD 0)))

/-! ### search trees -/

structure Ctx where
  k : Nat
  deriving Inhabited

/-- A relabelling that makes the prefix smaller, as (rows, columns). -/
partial def smaller (k : Nat) (p : Array Nat) (i : Nat) (pos : Array Nat) (ties used : Nat) (rho : List Nat) : Option (List Nat × List Nat) := Id.run do
  if i == p.size then return none
  let si := pop p[i]!
  for r in [0:p.size] do
    if used.testBit r then continue
    let x := p[r]!
    if pop x < si then break
    let mut q := pos; let mut m := 0; let mut t2 := 0; let mut a := 0
    while a < k do
      let mut b := a
      while b < k-1 && ties.testBit b do b := b + 1
      let mut w := a
      for z in [a:b+1] do
        if x.testBit pos[z]! then q := q.set! w pos[z]!; m := m + 2^w; w := w + 1
      let o := w
      for z in [a:b+1] do
        if !x.testBit pos[z]! then q := q.set! w pos[z]!; w := w + 1
      for z in [a:b] do
        if z+1 != o then t2 := t2 + 2^z
      a := b + 1
    if m < p[i]! then return some ((r::rho).reverse, q.toList)
    if m == p[i]! then
      if let some w := smaller k p (i+1) q t2 (used + 2^r) (r::rho) then return some w
  return none

/-- Write the column order `sg` as exchanges at equal distance. -/
partial def toSw (k : Nat) (sg cur : Array Nat) : Expr := Id.run do
  if sg == cur then return mkConst ``Sw.fin
  let mut best := (0, 0, 0)
  for d in [1:k] do
    let mut m := 0; let mut g := 0
    for i in [0:k-d] do
      if i ≥ d && m.testBit (i-d) then continue
      let gain := (if sg[i]! == cur[i+d]! then 1 else 0) + (if sg[i+d]! == cur[i]! then 1 else 0)
      if gain != 0 && sg[i]! != cur[i]! && sg[i+d]! != cur[i+d]! then m := m + 2^i; g := g + gain
    if g > best.1 then best := (g, m, d)
  let (_, m, d) := best
  let mut c := cur
  for i in [0:k-d] do
    if m.testBit i then c := (c.set! i cur[i+d]!).set! (i+d) cur[i]!
  return mkApp3 (mkConst ``Sw.ex) (lit m) (lit d) (toSw k sg c)

def code (k : Nat) (p : Array Nat) : Nat := p.foldl (fun c x => c * 2^k + x) 1

/-- `cand`: compatible rows in order of increasing key. -/
partial def build (k : Nat) (size place : Array Nat) (p : Array Nat) (cand : List Nat) (L need ti : Nat) : StateM (Array Nat) Expr := do
  match cand with
  | [] => return mkConst ``Tr.stop
  | x::rest =>
    if badA k x &&& ti != 0 then return ← build k size place p rest L need ti
    let s := size[x]!
    if L * s < need then return mkApp (mkConst ``Tr.cut) (lit place[x]!)
    let p' := p.push x
    match smaller k p' 0 (Array.range k) (2^(k-1)-1) 0 [] with
    | some (rho, sg) => return mkApp4 (mkConst ``Tr.wit) (lit place[x]!) (toSw k sg.toArray (Array.range k)) (litList (rho.map fun r => p'.size - 1 - r)) (← build k size place p rest L need ti)
    | none =>
      let need' := need - s
      let mut f := 0
      if need' ≤ 6*(L-1) then
        f := (← get).size
        modify (·.push (code k p'))
      let ints := p.map (· &&& x)
      let c := cand.filter fun y => ints.all fun z => size[z &&& y]! ≤ 3
      let child ← build k size place p' c (L-1) need' (ti &&& tieA k x)
      return mkApp4 (mkConst ``Tr.node) (lit place[x]!) (lit f) child (← build k size place p rest L need ti)

/-- Define `pre.N4, o4, l4`, the heavy pool `hP hR hH hX` and the light pools `six`, `rest`. -/
elab "tables " k:num ns:ident : command => do
  let k := k.getNat; let ns := (← getCurrNamespace) ++ ns.getId
  let l4 := four k; let q := l4.size
  let N4 := (Array.range k).map (avoidA 1 l4)
  defList (ns ++ `l4) l4.toList
  defList (ns ++ `N4) N4.toList
  defNat (ns ++ `o4) (2^q - 1)
  let hs := heavy k
  let (P,R,H,X) := poolNums (q+k-1) k (hs.map fun x => sig l4 x + 2^q * badA k x) hs
  defNat (ns ++ `hP) P; defNat (ns ++ `hR) R; defNat (ns ++ `hH) H; defNat (ns ++ `hX) X
  let B := q+1
  let n := (Array.range (k+1)).foldl (fun m s => if s ≤ 6 then max m (setsOf k s).size else m) 0
  let (fp, fT) := lookT 20 ((Array.range n).map fun i => (2^(B*(i+2)) - 2^B, B*(i+1)+q))
  defNat (ns ++ `fp) fp; defNat (ns ++ `fT) fT
  for e in [0:7] do
    let ps := setsOf k (6-e)
    let (P,R,H,X) := poolNums q k (ps.map (sig l4)) ps
    define (ns ++ Name.mkSimple s!"p{6-e}") (mkConst ``Pool) (poolE P R H X ps.size)

/-- Masks over the `t`-element sets of 16 rows, from bit 64 on, and a table for the set with a given number. -/
elab "rowTables " t:num ns:ident : command => do
  let t := t.getNat; let ns := (← getCurrNamespace) ++ ns.getId
  let e := setsOf 16 t
  let tags : Array Nat := #[10559280876738314731,8863282346886102335,12371560117245767324,18220050115269898429,8423830826985488660,9782058041461685073,3641986776240304775,3367872652525672255,7081345775765256033,14021294648305617004,11083142736431871891,9842338751143524784,10696436662368332343,10950574437895261329,4667734913601458948,4329138868954902912]
  defList (ns ++ `rows) ((List.range 16).map fun r => 2^64 * packA 1 (e.map fun y => if y.testBit r then 1 else 0) + tags[r]!)
  defNat (ns ++ `full) (2^64 * (2^e.size - 1))
  let start := if t == 11 then 4373 else 8009
  let (yp, yT) := lookT 16 (e.mapIdx fun i y => (2^(i+65) - 2^64, y)) start
  defNat (ns ++ `yp) yp; defNat (ns ++ `yT) yT

/-- Tables for `core`. Fields have 32 bits, and two fields come before the first one in tagged tables. -/
elab "coreTables " k:num ns:ident : command => do
  let k := k.getNat; let ns := (← getCurrNamespace) ++ ns.getId
  let front := fun (l : Array Nat) => Id.run do
    let mut r := #[]; let mut u := 0
    for x in l do if x &&& u == 0 then r := r.push x; u := u ||| x
    return r ++ l.filter (!r.contains ·)
  let l3 := front (setsOf k 3); let l2 := front (setsOf k 2); let w := 32
  defList (ns ++ `N1) ((List.range k).map (avoidA 1 l3)); defNat (ns ++ `o1) (2^l3.size - 1)
  let all := fun (l : Array Nat) (c : Nat) => packA w (l.map fun _ => c)
  defList (ns ++ `l3) l3.toList; defList (ns ++ `l2) l2.toList
  defNat (ns ++ `q3) l3.size; defNat (ns ++ `q2) l2.size
  defList (ns ++ `N3) ((List.range k).map (avoidA w l3)); defList (ns ++ `N2) ((List.range k).map (avoidA w l2))
  defNat (ns ++ `o3) (all l3 1); defNat (ns ++ `o2) (all l2 1)
  let (tp, tT) := lookT 8 ((Array.range 55).map fun t => (2^(t+1) - 1, t))
  defNat (ns ++ `tp) tp; defNat (ns ++ `tT) tT
  let (gp, gT) := lookT 8 ((Array.range l2.size).map fun t => (2^(w*(t+3)) - 1, t))
  defNat (ns ++ `gp) gp; defNat (ns ++ `gT) gT

elab "searchTree " k:num need:num name:ident : command => do
  let k := k.getNat; let need := need.getNat; let name := (← getCurrNamespace) ++ name.getId
  let size := (Array.range (2^k)).map pop
  let hs := heavy k
  let place := (Array.range hs.size).foldl (fun a i => a.set! hs[i]! (i+1)) (Array.replicate (2^k) 0)
  let (t, front) := (build k size place #[] (heavy k).toList.reverse 16 need (2^(k-1)-1)).run #[]
  define (name ++ `tree) (mkConst ``Tr) t
  defNat (name ++ `front) (packA 160 front)
  defNat (name ++ `count) front.size
  logInfo m!"{name}: {front.size} surviving prefixes"
end Karp.Gen
end LeapsInBounds.Proofs.Zarankiewicz17
