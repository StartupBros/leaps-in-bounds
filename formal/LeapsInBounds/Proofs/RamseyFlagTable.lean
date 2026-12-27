module

public import LeapsInBounds.Proofs.RamseyFlagCheck
public import LeapsInBounds.Proofs.RamseyTable
import all LeapsInBounds.Proofs.RamseyCounting
import all LeapsInBounds.Proofs.RamseyEdgeCounting
import all LeapsInBounds.Proofs.RamseyTable
import all LeapsInBounds.Proofs.RamseyFlagCount
import all LeapsInBounds.Proofs.RamseyFlagCheck
import Mathlib.Tactic.FinCases

/-!
# Tables of three-color Ramsey bounds with four-point certificates

A table is a list of cells `(a, b, c)`, smaller cells first, each with a number `n` and linear
bounds on the number of edges of each color (`Entry` of `RamseyTable`). For each cell a record says
why `R(a, b, c) ≤ n`: the neighborhood recursion from the earlier cells, a four-point certificate
(`RamseyFlagCheck`) with the earlier cells as caps and their edge bounds as rows, or the bound
`R(3, 6) ≤ 18`. The record also has the triangle certificates of the cell's own edge bounds
(`checkLine` of `RamseyTable`). The kernel checks the records (`checkRec`), and `good_grow` says
that the cells whose records pass, in order, are true. A two-color cell has `a = 2`.

A certificate is one number: a fingerprint of `16` bits, the counts of rows, edge squares and vertex
squares (`8` bits each), the widths `wy`, `wv`, `wz` of the multipliers, vector entries and weights
of the squares (`8`, `5`, `8` bits), then the rows (`9` bits of type and `wy` of multiplier), the
edge squares (`2` bits of color, `wz` of weight and `9` entries) and the vertex squares (`wz` of
weight and `3` entries). Nothing has to be proved about this reading: whatever is read, `check`
is sound.
-/

namespace LeapsInBounds.Proofs.RamseyCounting

open Finset

@[expose] public section

/-- Why the bound of a cell holds. -/
inductive FHow
  | recur
  | seed
  | flag (d : ℕ)

/-- A record: the cell, its bound, why it holds, the three bounds on the degrees (which the check
recomputes), and the certificates of the edge bounds. -/
structure FRec where
  a : ℕ
  b : ℕ
  c : ℕ
  n : ℕ
  how : FHow
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  lines : List LineRec

/-! ### Reading a certificate -/

def field (d pos w : ℕ) : ℕ := (d >>> pos) % 2 ^ w

def col3 (x : ℕ) : Fin 3 := ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩

def rowItem (t y : ℕ) : Item :=
  if t < 81 then .deg (col3 t) (col3 (t / 3)) (col3 (t / 9)) (col3 (t / 27)) y
  else if t < 162 then
    .mindeg (col3 (t - 81)) (col3 ((t - 81) / 3)) (col3 ((t - 81) / 9)) (col3 ((t - 81) / 27)) y
  else if t < 405 then .codeg (col3 (t - 162)) (col3 ((t - 162) / 3)) (col3 ((t - 162) / 9))
    (col3 ((t - 162) / 27)) (col3 ((t - 162) / 81)) y
  else .line (col3 (t - 405)) ((t - 405) / 3 + 6) y

def decode (d : ℕ) : List Item :=
  force (field d 16 8) fun nr => force (field d 24 8) fun ne => force (field d 32 8) fun nv =>
  force (field d 40 8) fun wy => force (field d 48 5) fun wv => force (field d 53 8) fun wz =>
  force (2 ^ (wv - 1)) fun half =>
  ((List.range nr).map fun k =>
    force (61 + k * (9 + wy)) fun p => rowItem (field d p 9) (field d (p + 9) wy)) ++
  ((List.range ne).map fun k =>
    force (61 + nr * (9 + wy) + k * (2 + wz + 9 * wv)) fun p =>
      .sqEdge (col3 (field d p 2)) (field d (p + 2) wz)
        (fun i => field d (p + 2 + wz + wv * i.val) wv - half)
        (fun i => half - field d (p + 2 + wz + wv * i.val) wv)) ++
  ((List.range nv).map fun k =>
    force (61 + nr * (9 + wy) + ne * (2 + wz + 9 * wv) + k * (wz + 3 * wv)) fun p =>
      .sqVert (field d p wz) (fun i => field d (p + wz + wv * i.val) wv - half)
        (fun i => half - field d (p + wz + wv * i.val) wv))

/-! ### Checking a record -/

/-- The number of the order of the colors that sorts `(x, y, z)`, in the list `perms`. -/
def permNo (x y z : ℕ) : Fin 6 :=
  let r0 := (if y < x then 1 else 0) + (if z < x then 1 else 0)
  let r1 := (if x ≤ y then 1 else 0) + (if z < y then 1 else 0)
  if r0 = 0 then (if r1 = 1 then 0 else 3)
  else if r0 = 1 then (if r1 = 0 then 1 else 5)
  else (if r1 = 1 then 2 else 4)

/-- The edge bounds of a cell with a color that needs no edge: none. -/
def noLines : List Ln := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 0⟩]

/-- The entry `e`, with its colors in the order `σ`, is the cell `(x, y, z)`. -/
def fits (e : Entry) (σ : Equiv.Perm (Fin 3)) (x y z : ℕ) : Bool :=
  ![e.a, e.b, e.c] (σ 0) == x && ![e.a, e.b, e.c] (σ 1) == y && ![e.a, e.b, e.c] (σ 2) == z

/-- The bound and the edge bounds of the cell `(x, y, z)`: trivial if one of the three is at most
`1`, else from the entry of the sorted cell. -/
def chOf (env : List Entry) (x y z : ℕ) : Option (ℕ × List Ln) :=
  if x ≤ 1 ∨ y ≤ 1 ∨ z ≤ 1 then some (1, noLines)
  else
    let lo := min x (min y z)
    let hi := max x (max y z)
    let mid := x + y + z - lo - hi
    match env.find? fun e => e.a == lo && e.b == mid && e.c == hi with
    | some e =>
      let σ := perms (permNo x y z)
      if fits e σ x y z then
        some (e.n, e.lines.map fun l => ⟨σ.symm l.color, l.A, l.B⟩)
      else none
    | none => none

/-- The bound on the degrees from the cell with number of points `o`. -/
def capOf (o : Option (ℕ × List Ln)) : ℕ := (o.map Prod.fst).getD 0 - 1

def linesOf (o : Option (ℕ × List Ln)) : List Ln := (o.map Prod.snd).getD []

def checkFHow (r : FRec) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln) : Bool :=
  match r.how with
  | .recur =>
    decide (D 0 + D 1 + D 2 + 2 ≤ r.n ∨ D 0 + D 1 + D 2 + 1 = r.n ∧ r.n % 2 = 1 ∧
      (D 0 % 2 = 1 ∨ D 1 % 2 = 1 ∨ D 2 % 2 = 1))
  | .seed => r.a == 2 && r.b == 3 && r.c == 6 && Nat.ble 18 r.n
  | .flag d => check ![r.a, r.b, r.c] r.n D E ch (decode d)

/-- Check the record `r` against the earlier cells `env`. -/
def checkFRec (env : List Entry) (r : FRec) : Bool :=
  let a := r.a
  let b := r.b
  let c := r.c
  let o0 := chOf env (a - 1) b c
  let o1 := chOf env a (b - 1) c
  let o2 := chOf env a b (c - 1)
  let p00 := chOf env (a - 2) b c
  let p11 := chOf env a (b - 2) c
  let p22 := chOf env a b (c - 2)
  let p01 := chOf env (a - 1) (b - 1) c
  let p02 := chOf env (a - 1) b (c - 1)
  let p12 := chOf env a (b - 1) (c - 1)
  let ch : Fin 3 → List Ln := ![linesOf o0, linesOf o1, linesOf o2]
  let D : Fin 3 → ℕ := ![r.c0, r.c1, r.c2]
  Nat.ble 2 a && Nat.ble 2 b && Nat.ble 2 c && o0.isSome && o1.isSome && o2.isSome &&
    p00.isSome && p11.isSome && p22.isSome && p01.isSome && p02.isSome && p12.isSome &&
    (capOf o0 == r.c0 && capOf o1 == r.c1 && capOf o2 == r.c2) &&
    checkFHow r D
      ![![capOf p00, capOf p01, capOf p02], ![capOf p01, capOf p11, capOf p12],
        ![capOf p02, capOf p12, capOf p22]] ch &&
    r.lines.all (checkLine ch D r.n)

def FRec.ent (r : FRec) : Entry :=
  ⟨r.a, r.b, r.c, r.n,
    baseLines ![r.c0, r.c1, r.c2] ++ r.lines.map fun l => ⟨l.color, l.A, l.B⟩⟩

/-- Check records one after the other, adding each to the known cells. -/
def checkAll : List Entry → List FRec → Bool
  | _, [] => true
  | env, r :: rs => checkFRec env r && checkAll (r.ent :: env) rs

/-- The cells of the records `rs` added to `env`. -/
def grow (env : List Entry) (rs : List FRec) : List Entry := rs.foldl (fun env r => r.ent :: env) env

/-- Whether `env` has the cell with at most `n` points. -/
def has (env : List Entry) (a b c n : ℕ) : Bool :=
  env.any fun e => e.a == a && e.b == b && e.c == c && Nat.ble e.n n

end

public section

/-! ### Soundness -/

lemma chOf_good {env : List Entry} (good : ∀ e ∈ env, e.Good) {x y z : ℕ} {o : ℕ × List Ln}
    (h : chOf env x y z = some o) :
    Bound ![x, y, z] o.1 ∧ ∀ l ∈ o.2, Line ![x, y, z] l.color l.A l.B den := by
  unfold chOf at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    obtain ⟨i, hi⟩ : ∃ i, (![x, y, z] : Fin 3 → ℕ) i ≤ 1 := by
      rcases h1 with h1 | h1 | h1
      exacts [⟨0, h1⟩, ⟨1, h1⟩, ⟨2, h1⟩]
    exact ⟨one i hi, fun l _ => Line.empty i _ hi _ _ _⟩
  · simp only at h
    split at h
    swap
    · simp at h
    rename_i e he
    split_ifs at h with h3
    obtain rfl := Option.some.inj h
    have ge := good e (List.mem_of_find?_eq_some he)
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at h3
    have eq : ∀ j, ![e.a, e.b, e.c] (perms (permNo x y z) j) = ![x, y, z] j := by
      intro j
      fin_cases j
      exacts [h3.1.1, h3.1.2, h3.2]
    refine ⟨Bound.ofPerm _ eq ge.1, fun l hl => ?_⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact Line.ofPerm _ eq (ge.2 l' hl')

variable (seed : Bound ![2, 3, 6] 18)
include seed

lemma checkFRec_good {env : List Entry} (good : ∀ e ∈ env, e.Good) {r : FRec}
    (h : checkFRec env r = true) : r.ent.Good := by
  unfold checkFRec at h
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, s0⟩, s1⟩, s2⟩, s00⟩, s11⟩, s22⟩, s01⟩, s02⟩, s12⟩,
    ⟨⟨c0, c1⟩, c2⟩⟩, how⟩, lns⟩ := h
  set k : Fin 3 → ℕ := ![r.a, r.b, r.c] with hkdef
  have hk : ∀ i, 2 ≤ k i := by
    intro i
    fin_cases i
    exacts [ha, hb, hc]
  have hk1 : ∀ i, 1 ≤ k i := fun i => le_trans one_le_two (hk i)
  -- a cell that was looked up
  have cap : ∀ (x y z : ℕ) (k' : Fin 3 → ℕ), k' = ![x, y, z] → (chOf env x y z).isSome = true →
      Bound k' (capOf (chOf env x y z) + 1) ∧
        ∀ l ∈ linesOf (chOf env x y z), Line k' l.color l.A l.B den := by
    intro x y z k' e s
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 s
    have g := chOf_good good ho
    rw [e, ho]
    refine ⟨g.1.mono ?_, fun l hl => g.2 l (by simpa [linesOf] using hl)⟩
    simp only [capOf, Option.map_some, Option.getD_some]
    omega
  set D : Fin 3 → ℕ := ![r.c0, r.c1, r.c2] with hD
  set ch : Fin 3 → List Ln := ![linesOf (chOf env (r.a - 1) r.b r.c),
    linesOf (chOf env r.a (r.b - 1) r.c), linesOf (chOf env r.a r.b (r.c - 1))] with hch
  have child : ∀ i, Bound (dec1 k i) (D i + 1) ∧
      ∀ l ∈ ch i, Line (dec1 k i) l.color l.A l.B den := by
    intro i
    fin_cases i
    · have := cap (r.a - 1) r.b r.c (dec1 k 0) (funext fun t => by fin_cases t <;> rfl) s0
      rw [c0] at this
      exact this
    · have := cap r.a (r.b - 1) r.c (dec1 k 1) (funext fun t => by fin_cases t <;> rfl) s1
      rw [c1] at this
      exact this
    · have := cap r.a r.b (r.c - 1) (dec1 k 2) (funext fun t => by fin_cases t <;> rfl) s2
      rw [c2] at this
      exact this
  have caps : ∀ i, Bound (dec1 k i) (D i + 1) := fun i => (child i).1
  have upd : ∀ i, Function.update k i (k i - 1) = dec1 k i := by
    intro i
    funext t
    unfold dec1
    by_cases e : t = i
    · subst e
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne e, ite_eq_right e]
  have bound : Bound k r.n := by
    unfold checkFHow at how
    cases hw : r.how with
    | recur =>
      simp only [hw, decide_eq_true_eq] at how
      refine RamseyCounting.step hk1 (D := D) (fun i => by rw [upd]; exact caps i) ?_
      have e : (∃ c, D c % 2 = 1) ↔ D 0 % 2 = 1 ∨ D 1 % 2 = 1 ∨ D 2 % 2 = 1 := by
        simp [Fin.exists_fin_succ]
      rw [e, Fin.sum_univ_three]
      exact how
    | seed =>
      simp only [hw, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at how
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, le⟩ := how
      have : k = ![2, 3, 6] := by rw [hkdef, e1, e2, e3]
      rw [this]
      exact seed.mono le
    | flag d =>
      simp only [hw] at how
      refine check_good hk caps (fun i j => ?_) (fun i => (child i).2) how
      fin_cases i <;> fin_cases j
      · exact (cap (r.a - 2) r.b r.c _ (funext fun t => by fin_cases t <;> rfl) s00).1
      · exact (cap (r.a - 1) (r.b - 1) r.c _ (funext fun t => by fin_cases t <;> rfl) s01).1
      · exact (cap (r.a - 1) r.b (r.c - 1) _ (funext fun t => by fin_cases t <;> rfl) s02).1
      · exact (cap (r.a - 1) (r.b - 1) r.c _ (funext fun t => by fin_cases t <;> rfl) s01).1
      · exact (cap r.a (r.b - 2) r.c _ (funext fun t => by fin_cases t <;> rfl) s11).1
      · exact (cap r.a (r.b - 1) (r.c - 1) _ (funext fun t => by fin_cases t <;> rfl) s12).1
      · exact (cap (r.a - 1) r.b (r.c - 1) _ (funext fun t => by fin_cases t <;> rfl) s02).1
      · exact (cap r.a (r.b - 1) (r.c - 1) _ (funext fun t => by fin_cases t <;> rfl) s12).1
      · exact (cap r.a r.b (r.c - 2) _ (funext fun t => by fin_cases t <;> rfl) s22).1
  refine ⟨bound, fun l hl => ?_⟩
  change l ∈ baseLines D ++ r.lines.map (fun l => (⟨l.color, l.A, l.B⟩ : Ln)) at hl
  show Line k l.color l.A l.B den
  rcases List.mem_append.1 hl with hl | hl
  · have triv : ∀ c : Fin 3, Line k c (-den) den den := fun c =>
      Line.conv (Line.smul 10000000 (Line.trivial c)) rfl rfl rfl
    have cp : ∀ c : Fin 3, Line k c (den * D c) 0 den := fun c =>
      Line.conv (Line.smul 10000000 (Line.cap (hk1 c) (by rw [upd]; exact caps c))) rfl rfl rfl
    simp only [baseLines, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [triv 0, cp 0, triv 1, cp 1, triv 2, cp 2]
  · obtain ⟨lr, hlr, rfl⟩ := List.mem_map.1 hl
    exact checkLine_good hk1 (ch := ch) (cap := D) (fun i => by rw [upd]; exact caps i)
      (fun i => by rw [upd]; exact (child i).2) bound (lns lr hlr)

/-- One part of a table. -/
theorem good_grow : ∀ (rs : List FRec) (env : List Entry), (∀ e ∈ env, e.Good) →
    checkAll env rs = true → ∀ e ∈ grow env rs, e.Good
  | [], env, good, _ => good
  | r :: rs, env, good, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    have one := checkFRec_good seed good h.1
    refine good_grow rs (r.ent :: env) (fun e he => ?_) h.2
    rcases List.mem_cons.1 he with rfl | he
    · exact one
    · exact good e he

omit seed in
/-- The bound of a cell of a good table. -/
theorem of_has {env : List Entry} (good : ∀ e ∈ env, e.Good) {a b c n : ℕ}
    (h : has env a b c n = true) : Bound ![a, b, c] n := by
  obtain ⟨e, he, hd⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hd
  obtain ⟨⟨⟨ea, eb⟩, ec⟩, le⟩ := hd
  have := (good e he).1
  rw [ea, eb, ec] at this
  exact this.mono le

end

end LeapsInBounds.Proofs.RamseyCounting
