import LeapsInBounds.Proofs.SchurFourCheck
import Lean.Elab.Command

/-!
# Four colors: certificates found while the file is compiled

The search for `SchurFourCheck.go`: unit propagation, failed colors, and a branch on the number whose
colors shrink the most; steps that no conflict needs are left out. Nothing here is proved or trusted:
the kernel checks each certificate that `schur4_cases%` makes.
-/

namespace LeapsInBounds.Proofs.SchurFour.Search

structure Col where
  sl : UInt64
  sh : UInt64
  fl : UInt64
  fh : UInt64
  rl : UInt64
  rh : UInt64

structure St where
  a : Col
  b : Col
  c : Col
  d : Col
  strict : Bool
  /-- one more than the largest number -/
  top : UInt64
  /-- the numbers `1, …, top - 1` -/
  allLo : UInt64
  allHi : UInt64

@[inline] def St.get (s : St) (i : Nat) : Col :=
  match i with | 0 => s.a | 1 => s.b | 2 => s.c | _ => s.d

@[inline] def St.set (s : St) (i : Nat) (v : Col) : St :=
  match i with
  | 0 => { s with a := v } | 1 => { s with b := v } | 2 => { s with c := v } | _ => { s with d := v }

def Col.put (k : Col) (strict : Bool) (top x : UInt64) : Col :=
  let ⟨sl, sh, fl, fh, rl, rh⟩ := k
  -- in the strict case also `x + x` and `x / 2`
  let z := x + x
  let fl := if strict && z < 64 then fl ||| (1 <<< z) else fl
  let fh := if strict && 64 ≤ z && z < 128 then fh ||| (1 <<< (z - 64)) else fh
  let z := x / 2
  let fl := if strict && x % 2 == 0 && z < 64 then fl ||| (1 <<< z) else fl
  let fh := if strict && x % 2 == 0 && 64 ≤ z then fh ||| (1 <<< (z - 64)) else fh
  -- sums `x + m` and differences `m - x`, `x - m`
  let fl := if x < 64 then fl ||| (sl <<< x) ||| (sl >>> x) ||| (sh <<< (64 - x)) else fl ||| (sh >>> (x - 64))
  let fh := if x < 64 then fh ||| (sh <<< x) ||| (sl >>> (64 - x)) ||| (sh >>> x) else fh ||| (sl <<< (x - 64))
  let y := top - x
  let fl := if y < 64 then fl ||| (rl >>> y) ||| (rh <<< (64 - y)) else fl ||| (rh >>> (y - 64))
  let fh := if y < 64 then fh ||| (rh >>> y) else fh
  let sl' := if x < 64 then sl ||| (1 <<< x) else sl
  let sh' := if x < 64 then sh else sh ||| (1 <<< (x - 64))
  let rl' := if y < 64 then rl ||| (1 <<< y) else rl
  let rh' := if y < 64 then rh else rh ||| (1 <<< (y - 64))
  ⟨sl', sh', fl, fh, rl', rh'⟩

@[inline] def St.put (s : St) (x c : Nat) : St := s.set c ((s.get c).put s.strict s.top x.toUInt64)

@[inline] def pc (x : UInt64) : UInt64 :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (x * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)

@[inline] def two (a b c d : UInt64) : UInt64 := (a &&& b) ||| ((a ||| b) &&& c) ||| ((a ||| b ||| c) &&& d)
@[inline] def three (a b c d : UInt64) : UInt64 := (a &&& b &&& c) ||| (((a &&& b) ||| ((a ||| b) &&& c)) &&& d)

/-- The lowest number in a nonempty pair of words. -/
@[inline] def low (l h : UInt64) : Nat :=
  if l != 0 then (l &&& (0 - l)).toNat.log2 else 64 + (h &&& (0 - h)).toNat.log2

@[inline] def mem (l h : UInt64) (x : Nat) : Bool :=
  if x < 64 then (l >>> x.toUInt64) &&& 1 != 0 else (h >>> (x - 64).toUInt64) &&& 1 != 0

inductive Rope where
  | one (n : Nat)
  | cat (a b : Rope)
  deriving Inhabited

def Rope.toList : Rope → List Nat → List Nat
  | .one n, t => n :: t
  | .cat a b, t => a.toList (b.toList t)

structure Mem where
  lem : Array Nat      -- at `68 c + x`: 0, or 1 + the number of the lemma forbidding `c` at `x`
  nlem : Nat
  pos : Array Nat      -- when each number got its color, for those that have one
  npos : Nat

abbrev M := StateM Mem

/-- `x` gets a color now. -/
def place (x : Nat) : M Unit :=
  modify fun ⟨lem, nlem, pos, npos⟩ => ⟨lem, nlem, pos.set! x npos, npos + 1⟩

def placeAll : List (St × Nat × Nat) → M Unit
  | [] => pure ()
  | (_, x, _) :: tr => do placeAll tr; place x

/-- A set of numbers and lemmas (bit `128 + L`) that explains why `x` can't take color `c`. -/
def why (s : St) (x c : Nat) : M Nat := do
  let l := (← get).lem[68 * c + x]!
  if l != 0 then return 1 <<< (127 + l)
  let k := s.get c
  let top := s.top.toNat
  if s.strict then
    if x + x < top && mem k.sl k.sh (x + x) then return 1 <<< (x + x)
    if x % 2 == 0 && mem k.sl k.sh (x / 2) then return 1 <<< (x / 2)
  -- the pair that was complete first: conflicts then need fewer numbers
  let pos := (← get).pos
  let mut best := 0
  let mut age := 1000000000
  -- `y` with `x + y` in the color, and `y` with `x - y` in it (`r` holds the reversed members)
  let xu := x.toUInt64
  let pl := k.sl &&& (if x < 64 then (k.sl >>> xu) ||| (k.sh <<< (64 - xu)) else k.sh >>> (xu - 64))
  let ph := k.sh &&& (if x < 64 then k.sh >>> xu else 0)
  let n := s.top - xu
  let ml := k.sl &&& (if n < 64 then (k.rl >>> n) ||| (k.rh <<< (64 - n)) else k.rh >>> (n - 64))
  let mh := k.sh &&& (if n < 64 then k.rh >>> n else 0)
  let mut l := pl ||| ml
  let mut h := ph ||| mh
  while (l ||| h) != 0 do
    let y := low l h
    if l != 0 then l := l &&& (l - 1) else h := h &&& (h - 1)
    if y != x then
      if mem ml mh y && y < x && x - y != y then
        let a := max pos[y]! pos[x - y]!
        if a < age then
          age := a
          best := (1 <<< y) ||| (1 <<< (x - y))
      if mem pl ph y && x + y < top then
        let a := max pos[y]! pos[x + y]!
        if a < age then
          age := a
          best := (1 <<< y) ||| (1 <<< (x + y))
  if best != 0 then return best
  return panic! "no reason"

@[inline] def has (d x : Nat) : Bool := (d >>> x) &&& 1 == 1
@[inline] def del (d x : Nat) : Nat := if has d x then d ^^^ (1 <<< x) else d

def conflict (s : St) (x : Nat) : M (Rope × Nat) := do
  let mut need := 0
  for e in [0:4] do
    need := need ||| (← why s x e)
  return (.one x, need)

/-- Unit propagation: the final state, the steps (newest first, with the state before each) and the
number with no color left, or 0. -/
partial def prop (s : St) (tr : List (St × Nat × Nat)) : St × List (St × Nat × Nat) × Nat :=
  let a := s.a
  let b := s.b
  let c := s.c
  let d := s.d
  let ul := s.allLo &&& ~~~(a.sl ||| b.sl ||| c.sl ||| d.sl)
  let uh := s.allHi &&& ~~~(a.sh ||| b.sh ||| c.sh ||| d.sh)
  let al := ul &&& ~~~a.fl
  let ah := uh &&& ~~~a.fh
  let bl := ul &&& ~~~b.fl
  let bh := uh &&& ~~~b.fh
  let cl := ul &&& ~~~c.fl
  let ch := uh &&& ~~~c.fh
  let dl := ul &&& ~~~d.fl
  let dh := uh &&& ~~~d.fh
  let ol := al ||| bl ||| cl ||| dl
  let oh := ah ||| bh ||| ch ||| dh
  let zl := ul &&& ~~~ol
  let zh := uh &&& ~~~oh
  if (zl ||| zh) != 0 then (s, tr, low zl zh)
  else
    let ml := ol &&& ~~~(two al bl cl dl)
    let mh := oh &&& ~~~(two ah bh ch dh)
    if (ml ||| mh) == 0 then (s, tr, 0)
    else
      let x := low ml mh
      let col := if mem al ah x then 0 else if mem bl bh x then 1 else if mem cl ch x then 2 else 3
      prop (s.put x col) ((s, x, col) :: tr)

/-- Put the forced steps in front of a certificate, leaving out those it doesn't need. -/
def wrap : List (St × Nat × Nat) → Rope × Nat → M (Rope × Nat)
  | [], r => pure r
  | (s, x, c) :: tr, (cert, need) => do
    if has need x then
      let mut need := del need x
      for e in [0:4] do
        if e != c then need := need ||| (← why s x e)
      wrap tr (.cat (.one x) cert, need)
    else wrap tr (cert, need)

/-- What a trial coloring is measured against. -/
structure Base where
  u : UInt64
  ex : UInt64
  t : UInt64

inductive Trial where
  | fail (c : Nat) (r : St × List (St × Nat × Nat) × Nat)
  | ok (score : Float)

/-- Try all colors of `x`. -/
def trial (s : St) (x : Nat) (base : Base) : Trial := Id.run do
  let mut pr : Float := 1
  let mut nb := 0
  for c in [0:4] do
    let k := s.get c
    if !mem k.fl k.fh x then
      nb := nb + 1
      let r := prop (s.put x c) []
      if r.2.2 != 0 then return .fail c r
      let a := r.1.a
      let b := r.1.b
      let c := r.1.c
      let d := r.1.d
      let ul := s.allLo &&& ~~~(a.sl ||| b.sl ||| c.sl ||| d.sl)
      let uh := s.allHi &&& ~~~(a.sh ||| b.sh ||| c.sh ||| d.sh)
      let al := ul &&& ~~~a.fl
      let ah := uh &&& ~~~a.fh
      let bl := ul &&& ~~~b.fl
      let bh := uh &&& ~~~b.fh
      let cl := ul &&& ~~~c.fl
      let ch := uh &&& ~~~c.fh
      let dl := ul &&& ~~~d.fl
      let dh := uh &&& ~~~d.fh
      let w3l := three al bl cl dl
      let w3h := three ah bh ch dh
      let u2 := pc ul + pc uh
      let e2 := pc (two al bl cl dl &&& ~~~w3l) + pc (two ah bh ch dh &&& ~~~w3h)
      let t2 := pc w3l + pc w3h
      -- 40 times (4 assigned + new pairs + 0.3 lost triples)
      let v : Int := 40 * (base.u.toNat - u2.toNat : Int) + 10 * (e2.toNat - base.ex.toNat : Int) +
        3 * (base.t.toNat - t2.toNat : Int)
      let dlt : Float := if v < 1 then 0.1 else v.toNat.toFloat / 10
      pr := pr * (dlt + 1)
  let w : Float := if nb == 2 then 1 else if nb == 3 then 2.5 else 6
  return .ok (Float.pow pr (1 / nb.toFloat) / w)

mutual
partial def go (s : St) : M (Rope × Nat) := do
  let (s', tr, conf) := prop s []
  placeAll tr
  let r ← if conf != 0 then conflict s' conf else split s'
  wrap tr r

/-- `s` is closed under unit propagation. -/
partial def split (s : St) : M (Rope × Nat) := do
  let a := s.a
  let b := s.b
  let c := s.c
  let d := s.d
  let ul := s.allLo &&& ~~~(a.sl ||| b.sl ||| c.sl ||| d.sl)
  let uh := s.allHi &&& ~~~(a.sh ||| b.sh ||| c.sh ||| d.sh)
  let al := ul &&& ~~~a.fl
  let ah := uh &&& ~~~a.fh
  let bl := ul &&& ~~~b.fl
  let bh := uh &&& ~~~b.fh
  let cl := ul &&& ~~~c.fl
  let ch := uh &&& ~~~c.fh
  let dl := ul &&& ~~~d.fl
  let dh := uh &&& ~~~d.fh
  let t3l := three al bl cl dl
  let t3h := three ah bh ch dh
  let exl := two al bl cl dl &&& ~~~t3l
  let exh := two ah bh ch dh &&& ~~~t3h
  let base : Base := ⟨pc ul + pc uh, pc exl + pc exh, pc (ul &&& t3l) + pc (uh &&& t3h)⟩
  let mut l := if (exl ||| exh) != 0 then exl else ul
  let mut h := if (exl ||| exh) != 0 then exh else uh
  let mut best : Float := -1
  let mut bx := 0
  while (l ||| h) != 0 do
    let x := low l h
    if l != 0 then l := l &&& (l - 1) else h := h &&& (h - 1)
    match trial s x base with
    | .fail c (s', tr, conf) =>
      place x
      placeAll tr
      return ← failed s x c s' tr conf
    | .ok sc => if sc > best then
                  best := sc
                  bx := x
  branch s bx 0 (.one bx) 0

/-- `x` can't take color `c`: the forced steps from there end with `conf` without a color. -/
partial def failed (s : St) (x c : Nat) (s' : St) (tr : List (St × Nat × Nat)) (conf : Nat) :
    M (Rope × Nat) := do
  let (c1, d1) ← wrap tr (← conflict s' conf)
  if !has d1 x then return (c1, d1)
  let d1 := del d1 x
  let L := (← get).nlem
  modify fun ⟨lem, _, pos, npos⟩ => ⟨lem.set! (68 * c + x) (L + 1), L + 1, pos, npos⟩
  let k := s.get c
  let k := if x < 64 then { k with fl := k.fl ||| (1 <<< x.toUInt64) }
    else { k with fh := k.fh ||| (1 <<< (x - 64).toUInt64) }
  let (c2, d2) ← go (s.set c k)
  modify fun ⟨lem, _, pos, npos⟩ => ⟨lem.set! (68 * c + x) 0, L, pos, npos⟩
  if !has d2 (128 + L) then return (c2, d2)
  return (.cat (.one (x + 68 * (c + 1))) (.cat c1 c2), del d2 (128 + L) ||| d1)

partial def branch (s : St) (x c : Nat) (cert : Rope) (need : Nat) : M (Rope × Nat) := do
  if c < 4 then
    let k := s.get c
    if mem k.fl k.fh x then branch s x (c + 1) cert (need ||| (← why s x c))
    else
      place x
      let (c1, d1) ← go (s.put x c)
      if !has d1 x then return (c1, d1)
      branch s x (c + 1) (.cat cert c1) (need ||| del d1 x)
  else return (cert, need)
end

def emptyCol : Col := ⟨0, 0, 0, 0, 0, 0⟩

/-- Nothing colored, numbers `1, …, top - 1`. -/
def init (strict : Bool) (top : Nat) : St :=
  let allLo : UInt64 := if top < 64 then (1 <<< top.toUInt64) - 2 else 0xfffffffffffffffe
  let allHi : UInt64 := if top ≤ 64 then 0 else (1 <<< (top - 64).toUInt64) - 1
  ⟨emptyCol, emptyCol, emptyCol, emptyCol, strict, top.toUInt64, allLo, allHi⟩

/-- Color `1, …, q.length`, the color of the last number first. -/
def start (s : St) : List Nat → St
  | [] => s
  | e :: q => (start s q).put (q.length + 1) e

/-- The certificate for a start. -/
def certify (s : St) (q : List Nat) : List Nat :=
  let pos := (Array.range 68).map (· - 1)    -- the start: `1, 2, …` in turn
  let ((cert, _), _) := (go (start s q)).run ⟨Array.replicate 272 0, 0, pos, 68⟩
  cert.toList []

def Col.unused (k : Col) : Bool := (k.sl ||| k.sh ||| k.fl ||| k.fh ||| k.rl ||| k.rh) == 0

/-- The starts of length `n`, in the order of `cubes`. -/
def starts (s : St) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (starts s n).flatMap fun q =>
      let t := start s q
      ([0, 1, 2, 3].filter fun e =>
        !(mem (t.get e).fl (t.get e).fh (n + 1) ||
          (e != 0 && (t.get e).unused && (t.get (e - 1)).unused))).map (· :: q)

/-- Numbers packed `9` bits each, `32` to a literal. -/
partial def pack (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | _ => (l.take 32).foldr (fun v m => v + 512 * m) 0 :: pack (l.drop 32)

/-- Forbid color `c` for `x`. -/
def ban (s : St) (x c : Nat) : St :=
  let k := s.get c
  s.set c (if x < 64 then { k with fl := k.fl ||| (1 <<< x.toUInt64) }
    else { k with fh := k.fh ||| (1 <<< (x - 64).toUInt64) })

/-- For the certificate of the state `s` that starts at place `i`, and every certificate inside it,
note at its first place where it ends. One pass: a long certificate is cut many times. -/
partial def ends (s : St) (cert : Array Nat) (i : Nat) (e : Array Nat) : Array Nat := Id.run do
  let v := cert[i]!
  let x := v % 68
  let m := v / 68
  let mut e := e
  let mut j := i + 1
  if m != 0 then
    e := ends (s.put x (m - 1)) cert j e
    j := e[j]!
    e := ends (ban s x (m - 1)) cert j e
    j := e[j]!
  else
    for c in [0:4] do
      if !mem (s.get c).fl (s.get c).fh x then
        e := ends (s.put x c) cert j e
        j := e[j]!
  return e.set! i j

/-! ### The state with whole numbers, as the checker computes it

Theorems of a cut certificate state these numbers, so that the kernel need not work through the
whole path to a state. -/

/-- `s`, `r`, `f` of a color, as `SchurFour.Col`. -/
structure ColN where
  s : Nat
  r : Nat
  f : Nat

instance : Inhabited ColN := ⟨⟨0, 0, 0⟩⟩

def ColN.put (strict : Bool) (T : Nat) (k : ColN) (x : Nat) : ColN :=
  let s' := k.s ||| (1 <<< x)
  let f := k.f ||| (((if strict then s' else k.s) <<< x) ||| (k.s >>> x) ||| (k.r >>> (T - x)))
  let f := if strict && x % 2 == 0 then f ||| (1 <<< (x / 2)) else f
  ⟨s', k.r ||| (1 <<< (T - x)), f⟩

def ColN.ban (k : ColN) (x : Nat) : ColN := ⟨k.s, k.r, k.f ||| (1 <<< x)⟩

def startN (strict : Bool) (T : Nat) : List Nat → Array ColN
  | [] => Array.replicate 4 ⟨0, 0, 0⟩
  | e :: q => (startN strict T q).modify e (·.put strict T (q.length + 1))

/-- The longest certificate of one theorem; kernel memory grows with the length. -/
def longest : Nat := 30000

open Lean Elab Command Meta

def natList (l : List Nat) : Expr :=
  let nat := mkConst ``Nat
  l.foldr (fun v e => mkApp3 (mkConst ``List.cons [0]) nat (mkRawNatLit v) e)
    (mkApp (mkConst ``List.nil [0]) nat)

/-- The names and terms that don't change within one command. -/
structure Ctx where
  strict : Bool
  top : Nat
  wE : Expr
  topE : Expr
  ns : Name

def addThm (C : Ctx) (type value : Expr) : StateT Nat MetaM Expr := do
  let i ← get
  set (i + 1)
  let name := C.ns ++ Name.mkSimple s!"part{i}"
  addDecl <| .thmDecl { name, levelParams := [], type, value }
  return mkConst name

def stE (n : Array ColN) : Expr :=
  let col (k : ColN) := mkApp3 (mkConst ``LeapsInBounds.Proofs.SchurFour.Col.mk)
    (mkRawNatLit k.s) (mkRawNatLit k.r) (mkRawNatLit k.f)
  mkApp4 (mkConst ``LeapsInBounds.Proofs.SchurFour.St.mk) (col n[0]!) (col n[1]!) (col n[2]!)
    (col n[3]!)

/-- A proof of `RefutedS w T (stE n)`, where `s` and `n` are the same state and its certificate
starts at place `i`. -/
partial def prove (C : Ctx) (n : Array ColN) (s : St) (cert e : Array Nat) (i : Nat) :
    StateT Nat MetaM Expr := do
  let j := e[i]!
  let sE := stE n
  let type := mkApp3 (mkConst ``RefutedS) C.wE C.topE sE
  let refl (b : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b
  if j - i ≤ longest then
    let certE := natList (pack (cert.extract i j).toList)
    let chk := mkApp4 (mkConst ``check) C.wE C.topE sE certE
    return ← addThm C type
      (mkApp5 (mkConst ``refuted_of_check) C.wE C.topE sE certE (refl chk))
  let v := cert[i]!
  let x := v % 68
  let m := v / 68
  let xE := mkRawNatLit x
  let eE (c : Nat) : Expr := toExpr (Fin.ofNat 4 c)
  let putE (c : Nat) := mkApp5 (mkConst ``LeapsInBounds.Proofs.SchurFour.St.put) C.wE C.topE sE (eE c) xE
  let putN (c : Nat) := n.modify c (·.put C.strict C.top x)
  let freeE := refl (mkApp3 (mkConst ``free) C.topE sE xE)
  if m != 0 then
    let c := m - 1
    let p1 ← prove C (putN c) (s.put x c) cert e (i + 1)
    let p2 ← prove C (n.modify c (·.ban x)) (ban s x c) cert e e[i + 1]!
    addThm C type
      (mkAppN (mkConst ``ref_fail) #[C.wE, C.topE, sE, eE c, xE, freeE, p1, p2])
  else
    let mut k := i + 1
    let mut args := #[C.wE, C.topE, sE, xE, freeE]
    for c in [0:4] do
      let hasE := mkApp2 (mkConst ``LeapsInBounds.Proofs.SchurFour.has)
        (mkApp (mkConst ``LeapsInBounds.Proofs.SchurFour.Col.f) (mkApp2 (mkConst ``LeapsInBounds.Proofs.SchurFour.St.get) sE (eE c))) xE
      let left := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) hasE (mkConst ``true)
      let right := mkApp3 (mkConst ``RefutedS) C.wE C.topE (putE c)
      if mem (s.get c).fl (s.get c).fh x then
        args := args.push (mkApp3 (mkConst ``Or.inl) left right (refl hasE))
      else
        let p ← prove C (putN c) (s.put x c) cert e k
        args := args.push (mkApp3 (mkConst ``Or.inr) left right p)
        k := e[k]!
    addThm C type (mkAppN (mkConst ``ref_branch) args)

/-- `schur4_cases% w N depth lo hi`: with `l` the starts number `lo` to `hi - 1` of length `depth`,
define `l` and prove `ok : ∀ q ∈ l, Refuted w (N + 1) q`. `w` is `1` for the strict version. The
certificates are found here and checked by the kernel; nothing here is trusted. -/
elab "schur4_cases% " w:num n:num depth:num lo:num hi:num : command => liftTermElabM do
  let strict := w.getNat == 1
  let top := n.getNat + 1
  let s := init strict top
  let all := starts s depth.getNat
  let mine := (all.drop lo.getNat).take (hi.getNat - lo.getNat)
  let ns ← getCurrNamespace
  let C : Ctx := { strict, top, wE := toExpr strict, topE := mkRawNatLit top, ns }
  let finT := mkApp (mkConst ``Fin) (mkRawNatLit 4)
  let listT := mkApp (mkConst ``List [0]) finT
  let nil := mkApp (mkConst ``List.nil [0]) finT
  let qE (q : List Nat) : Expr := q.foldr (fun e l =>
    mkApp3 (mkConst ``List.cons [0]) finT (toExpr (Fin.ofNat 4 e)) l) nil
  let mut entries := 0
  let mut proofs : Array Expr := #[]
  let mut count := 0
  for q in mine do
    let cert := (certify s q).toArray
    entries := entries + cert.size
    let (p, count') ← (prove C (startN strict top q) (start s q) cert
      (if cert.size ≤ longest then #[cert.size]
       else ends (start s q) cert 0 (Array.replicate cert.size 0)) 0).run count
    count := count'
    proofs := proofs.push p
  let llT := mkApp (mkConst ``List [0]) listT
  let lE (l : List (List Nat)) : Expr := l.foldr (fun q t =>
      mkApp3 (mkConst ``List.cons [0]) listT (qE q) t) (mkApp (mkConst ``List.nil [0]) listT)
  addDecl <| .defnDecl
    { name := ns ++ `l, levelParams := [], type := llT, value := lE mine,
      hints := .abbrev, safety := .safe }
  let mut proof := mkApp2 (mkConst ``forall_nil) C.wE C.topE
  let mut tail : List (List Nat) := []
  for (q, p) in (mine.zip proofs.toList).reverse do
    proof := mkApp6 (mkConst ``forall_cons) C.wE C.topE (qE q) (lE tail) p proof
    tail := q :: tail
  let bodyT := mkForall `q .default listT <| mkForall `h .default
    (mkApp5 (mkConst ``Membership.mem [0, 0]) listT llT
      (mkApp (mkConst ``List.instMembership [0]) listT) (mkConst (ns ++ `l)) (mkBVar 0))
    (mkApp3 (mkConst ``Refuted) C.wE C.topE (mkBVar 1))
  addDecl <| .thmDecl { name := ns ++ `ok, levelParams := [], type := bodyT, value := proof }
  logInfo m!"starts {lo.getNat} to {hi.getNat} of {all.length}: {entries} certificate entries, \
    {count} theorems"

end LeapsInBounds.Proofs.SchurFour.Search
