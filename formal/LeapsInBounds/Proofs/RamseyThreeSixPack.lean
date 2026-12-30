import LeapsInBounds.Proofs.RamseyThreeSixSound
import LeapsInBounds.Proofs.RamseyThreeSixTab
import LeapsInBounds.Proofs.RamseyThreeTable

/-!
# Packed certificates on six points

`cert_six% name a b c n two env "..."` unpacks a certificate for `R(a, b, c) ≤ n`, adds its images under
the exchanges of equal colors and computes the tables of values. `blocks_six%` and `reps_six%` state
what `six_good` needs of them, checked by the kernel. Nothing is proved about the unpacking.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-- Joins checks of consecutive ranges. -/
lemma allFrom_append {f : ℕ → Bool} {lo n n' : ℕ} (h : allFrom f lo n = true)
    (h' : allFrom f (lo + n) n' = true) : allFrom f lo (n + n') = true :=
  allFrom_iff.2 fun i h1 h2 => by
    by_cases h3 : i < lo + n
    · exact allFrom_iff.1 h i h1 h3
    · exact allFrom_iff.1 h' i (by omega) (by omega)

lemma below_succ_of {P : ℕ → Prop} {n : ℕ} (h : ∀ j < n, P j) (hn : P n) : ∀ j < n + 1, P j :=
  fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun e => e ▸ hn

lemma below_zero_of {P : ℕ → Prop} : ∀ j < 0, P j := fun j hj => absurd hj (Nat.not_lt_zero j)

/-! ### Unpacking; nothing is proved about it -/

namespace SixPack

/-- Reads digits, the lowest first, each in its own base. -/
abbrev R := StateM ℕ

def dig (M : ℕ) : R ℕ := modifyGet fun D => (D % M, D / M)

/-- A square as its values at the 81 patterns, or a product with its weight. -/
inductive Raw
  | sq (y : Array ℤ)
  | pr (slack : Bool) (v t t' : ℕ)

/-- The vectors with the signs `ε` under the commuting involutions `G`, by their values on orbits:
the patterns of each orbit with their signs. -/
def orbits (K : Array ℕ) (G : Array (List ℕ × List ℕ)) (ε : Array ℕ) : Array (List (ℕ × ℤ)) :=
  Id.run do
    let mut out := #[]
    let mut seen := 0
    for p in K do
      if !seen.testBit p then
        let mut l := [(p, (1 : ℤ))]
        for i in [0:G.size] do
          let (s, π) := G[i]!
          let act := fun (p : ℕ) =>
            s.foldr (fun i a => 3 * a + π.getD (p / 3 ^ i % 3) 0) 0
          l := l ++ l.map fun (q, x) => (act q, if ε[i]! = 1 then -x else x)
        for (q, _) in l do seen := seen ||| 1 <<< q
        if l.all fun (q, x) => q != p || x == 1 then out := out.push l
    return out

/-- A block: its base, the patterns, symmetries of the base, and for each choice of signs the rows of
a triangular factor (`c`: the scale of each column); then the products. -/
def block : R (ℕ × Array Raw) := do
  let ρ ← dig 1024
  let mut K := #[]
  for p in [0:81] do
    if (← dig 2) = 1 then K := K.push p
  let g ← dig 4
  let parts ← dig 8
  let mut G := #[]
  for _ in [0:g] do
    let s := (lists 4 4).getD (← dig 24) []
    G := G.push (s, (lists 3 3).getD (← dig 6) [])
  let mut out := #[]
  for _ in [0:parts] do
    let mut ε := #[]
    for _ in [0:g] do ε := ε.push (← dig 2)
    let O := orbits K G ε
    let m ← dig 16
    let mut c := #[]
    for _ in O do c := c.push (← dig (m + 1))
    let mut left := Array.range O.size
    for _ in [0:← dig 82] do
      let i ← dig left.size
      let e ← dig 24
      let a ← dig 4
      let M := (a + 4) * 2 ^ (← dig 24)
      let mut y := Array.replicate 81 (0 : ℤ)
      for j in left do
        let z := ((← dig M : ℕ) : ℤ) - (M / 2 : ℕ)
        for (q, x) in O[j]! do y := y.set! q (x * z * 2 ^ (e + c[j]!))
      left := left.eraseIdx! i
      out := out.push (.sq y)
  let N ← dig 4096
  let F ← dig 256
  let mut T := #[]
  for _ in [0:F] do
    let t ← dig 256
    T := T.push (t, ← dig 2)
  for _ in [0:N] do
    let (t, _) := T[← dig F]!
    let (t', s) := T[← dig F]!
    let e ← dig 64
    let z ← dig (2 ^ (← dig 40))
    out := out.push (.pr (s == 1) (z * 2 ^ e) t t')
  return (ρ, out)

def cert : R (Array (ℕ × Array Raw)) := do
  let mut out := #[]
  for _ in [0:← dig 64] do out := out.push (← block)
  return out

/-- Replaces the digits of `p` in base `r`: place `i` gets `c` of the digit at the place `s i`. -/
def move (r : ℕ) (c : ℕ → ℕ) (s : List ℕ) (p : ℕ) : ℕ :=
  s.foldr (fun i (a : ℕ × ℕ) => (a.1 + a.2 * c (p / r ^ i % r), a.2 * r)) (0, 1) |>.1

def image (c : ℕ → ℕ) (s : List ℕ) : Raw → Item
  | .sq y => .sq ((List.range 81).foldl (fun a p =>
      a + (y[p]! + (off : ℤ)).toNat <<< (24 * move 3 c s p)) 0)
  | .pr sl v t t' =>
    let f := move 4 (fun x => if x = 3 then 3 else c x) s
    if sl then .slack v (f t) (f t') else .mul v (f t) (f t')

/-- The items for each of the 66 representatives. -/
def expand (k : Array ℕ) (C : Array (ℕ × Array Raw)) : Array (Array Item) := Id.run do
  let mut out := Array.replicate 66 #[]
  for π in lists 3 3 do
    let c := fun x => π.getD x 0
    if (List.range 3).all fun x => k[c x]! == k[x]! then
      for (ρ, l) in C do
        let ρ' := (List.range 6).foldl (fun a e => a + 3 ^ e * c (ρ / 3 ^ e % 3)) 0
        match ords.find? fun s => threeReps4.contains (pRoot s ρ') with
        | some s =>
          let j := threeReps4.idxOf (pRoot s ρ')
          out := out.set! j (out[j]! ++ l.map (image c s))
        | none => pure ()
  return out

/-- The rows of the values of a block, plus `2 ^ 127`. -/
def rows (k : Fin 3 → ℕ) (n : ℕ) (U : (Fin 3 → ℕ) → ℕ) (ρ : ℕ) (l : Array Item) : Array ℕ := Id.run do
  let m : ℤ := (n : ℤ) - 4
  let vec := fun (f : Array ℤ) => (List.range 81).foldr (fun p (a : ℤ) => a * 2 ^ 128 + f[p]!) 0
  let one := vec (Array.replicate 81 1)
  let mut R := Array.replicate 81 (2 ^ 127 * one)
  for it in l do
    match it with
    | .sq a =>
      let y := (Array.range 81).map fun p => (field a p : ℤ) - off
      let Y := vec y
      let S := vec (y.map fun z => z * z)
      for q in [0:81] do
        R := R.modify q (· + (2 * (m - 1) * y[q]! * Y + S + y[q]! * y[q]! * one))
    | .mul v t t' =>
      let f := (Array.range 81).map fun p => (ind 3 4 t p : ℤ)
      let g := (Array.range 81).map fun p => (ind 3 4 t' p : ℤ)
      let (F, G, H) := (vec f, vec g, vec (f.zipWith (· * ·) g))
      let c : ℤ := cap 3 4 k U ρ t
      for q in [0:81] do
        R := R.modify q (· + v * (c * (G + g[q]! * one) -
          ((m - 1) * (g[q]! * F + f[q]! * G) + H + f[q]! * g[q]! * one)))
    | .slack v t t' =>
      let f := (Array.range 81).map fun p => (ind 3 4 t p : ℤ)
      let g := (Array.range 81).map fun p => (ind 3 4 t' p : ℤ)
      let (F, G, H) := (vec f, vec g, vec (f.zipWith (· * ·) g))
      let c : ℤ := cap 3 4 k U ρ t
      let c' : ℤ := cap 3 4 k U ρ t'
      for q in [0:81] do
        R := R.modify q (· + v * (2 * c * c' * one + m * (m - 1) * (g[q]! * F + f[q]! * G) +
          m * (H + f[q]! * g[q]! * one) - m * (c * (G + g[q]! * one) + c' * (F + f[q]! * one))))
  return R.map Int.toNat

end SixPack

open Lean

instance : ToExpr Item where
  toTypeExpr := mkConst ``Item
  toExpr
    | .sq a => mkApp (mkConst ``Item.sq) (mkRawNatLit a)
    | .mul v t t' => mkApp3 (mkConst ``Item.mul) (mkRawNatLit v) (mkRawNatLit t) (mkRawNatLit t')
    | .slack v t t' => mkApp3 (mkConst ``Item.slack) (mkRawNatLit v) (mkRawNatLit t) (mkRawNatLit t')

/-- The number written in base 91 with the characters from `#` to `~` without the backslash. -/
def b91 (s : String) : ℕ :=
  let l := ((s.toList.filter (· != '\n')).map fun c =>
    if c.toNat < 92 then c.toNat - 35 else c.toNat - 36).toArray
  -- in parts, for speed
  (List.range (l.size / 256 + 1)).foldr (fun i a => a * 91 ^ 256 +
    (l.extract (256 * i) (256 * i + 256)).foldr (fun d a => a * 91 + d) 0) 0

/-! ### Commands -/

open Elab Command in
/-- The definitions of a certificate: its items and tables. -/
elab "cert_six% " x:ident a:num b:num c:num n:num "[" two:(num num num),* "]" "[" env:(num num num num),* "]" s:str : command => do
  let ks := #[a.getNat, b.getNat, c.getNat]
  let e := env.getElems.toList.map fun e => (e.raw[0].toNat, e.raw[1].toNat, e.raw[2].toNat, e.raw[3].toNat)
  let ns ← getCurrNamespace
  let nm := fun (t : String) => ns ++ x.getId ++ Name.mkSimple t
  let k : Fin 3 → ℕ := fun i => ks[i.val]!
  let e2 := two.getElems.toList.map fun e => (e.raw[0].toNat, e.raw[1].toNat, e.raw[2].toNat)
  let U := U3 e2 e
  let nat := mkConst ``Nat
  let add := fun (t : String) (ty v : Expr) => liftCoreM <| addAndCompile <| .defnDecl
    { name := nm t, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  let items := SixPack.expand ks (SixPack.cert.run' (b91 s.getString)).run
  let li := mkApp (mkConst ``List [0]) (mkConst ``Item)
  let tn := mkApp (mkConst ``Tree) nat
  add "two" (toTypeExpr (List (ℕ × ℕ × ℕ))) (toExpr e2)
  add "env" (toTypeExpr (List (ℕ × ℕ × ℕ × ℕ))) (toExpr e)
  add "k" (mkApp (mkConst ``List [0]) nat) (toExpr ks.toList)
  add "IT" (mkApp (mkConst ``Tree) li) (treeE li (fun j => toExpr items[j]!.toList) 66)
  for j in [0:66] do
    let r := SixPack.rows k n.getNat U (threeReps4.getD j 0) items[j]!
    add s!"T{j}" tn (treeE nat (fun q => mkRawNatLit r[q]!) 81)
  add "TT" (mkApp (mkConst ``Tree) tn) (treeE tn (fun j => mkConst (nm s!"T{j}")) 66)

open Elab Command in
/-- The checks of the blocks `lo, ..., lo + n - 1` of a certificate for `R(a, b, c) ≤ n`. -/
elab "blocks_six% " x:ident a:num b:num c:num n:num lo:num len:num : command => do
  let id := fun (t : String) => mkIdent (x.getId ++ Name.mkSimple t)
  for i in [0:len.getNat] do
    let j := lo.getNat + i
    elabCommand (← `(theorem $(id s!"b{j}") : blockOk ![$a, $b, $c] $n (U3 $(id "two") $(id "env"))
      (threeReps4.getD $(quote j) 0) (Tree.get [] $(id "IT") $(quote j))
      (Tree.get .nil $(id "TT") $(quote j)) = true :=
      (blockOk2_eq _ _ _ _ _ _).symm.trans (by decide +kernel)))

open Elab Command in
/-- The checks of all blocks, put together. -/
elab "all_blocks_six% " x:ident a:num b:num c:num n:num : command => do
  let id := fun (t : String) => mkIdent (x.getId ++ Name.mkSimple t)
  let mut p ← `(below_zero_of)
  for j in [0:66] do p ← `(below_succ_of $p $(id s!"b{j}"))
  elabCommand (← `(theorem $(id "blocks") : ∀ j < 66, blockOk ![$a, $b, $c] $n (U3 $(id "two") $(id "env"))
    (threeReps4.getD j 0) (Tree.get [] $(id "IT") j) (Tree.get .nil $(id "TT") j) = true := $p))

open Elab Command in
/-- The checks of the sums over the colorings of six points, part `p` of 4. -/
elab "reps_six% " x:ident a:num b:num c:num p:num : command => do
  let id := fun (t : String) => mkIdent (x.getId ++ Name.mkSimple t)
  for i in [6 * p.getNat:6 * p.getNat + 6] do
    elabCommand (← `(theorem $(id s!"r{i}") : allFrom (fun j => repOk ![$a, $b, $c] $(id "TT")
      (sixReps.get 0 j)) $(quote (1063 * i)) $(quote (min 1063 (25506 - 1063 * i))) = true := by
        decide +kernel))

open Elab Command in
/-- The checks of all sums, put together. -/
elab "all_reps_six% " x:ident a:num b:num c:num : command => do
  let id := fun (t : String) => mkIdent (x.getId ++ Name.mkSimple t)
  let mut p ← `($(id "r0"))
  for i in [1:24] do p ← `(allFrom_append $p $(id s!"r{i}"))
  elabCommand (← `(theorem $(id "reps") : ∀ j < 25506, repOk ![$a, $b, $c] $(id "TT")
    (sixReps.get 0 j) = true := fun j hj => allFrom_iff.1 $p j (Nat.zero_le _) (by omega)))

end LeapsInBounds.Proofs.RamseyPoints
