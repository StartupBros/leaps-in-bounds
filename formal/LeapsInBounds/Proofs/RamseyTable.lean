module

public import LeapsInBounds.Proofs.RamseyEdgeCounting
import all LeapsInBounds.Proofs.RamseyCounting
import all LeapsInBounds.Proofs.RamseyEdgeCounting
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A checker for tables of three-color Ramsey bounds

A table is a list of entries, one for each cell `(a, b, c)`, smaller cells first: a bound
`R(a, b, c) ≤ n` and linear bounds on the number of edges of each color. For each entry a record
gives the data of the counting (`RamseyEdgeCounting`) that proves it from the earlier entries of
the cells `(a - 1, b, c)`, `(a, b - 1, c)` and `(a, b, c - 1)`. `checkRec` checks one record, and
`upTo_step` says that the entries whose records pass, in order, are true. Two colors are cells
with a `2`. The tables of `RamseyFlagTable` use these entries and `checkLine` for their edge
bounds.
-/

namespace LeapsInBounds.Proofs.RamseyCounting

open Finset

@[expose] public section

/-- The denominator of the coefficients of all lines. -/
def den : ℤ := 10000000

/-- The line `den * 2 e ≤ n (A + B n)` for the edges of one color. -/
structure Ln where
  color : Fin 3
  A : ℤ
  B : ℤ
deriving DecidableEq

/-- What is known of a cell. -/
structure Entry where
  a : ℕ
  b : ℕ
  c : ℕ
  n : ℕ
  lines : List Ln
deriving DecidableEq

def Entry.Good (e : Entry) : Prop :=
  Bound ![e.a, e.b, e.c] e.n ∧ ∀ l ∈ e.lines, Line ![e.a, e.b, e.c] l.color l.A l.B den

/-- A smaller cell: its position in the table, and the permutation of the colors. -/
structure Ref where
  idx : ℕ
  perm : Fin 6

/-- `y` times the line number `t` of the smaller cell `i`, which is for its color `j`. -/
structure Use where
  i : Fin 3
  j : Fin 3
  t : ℕ
  y : ℕ

/-- Multipliers, and the point `(p0, p1, p2) / m` of the tangent plane. -/
structure Cert where
  L01 : ℤ
  L02 : ℤ
  L12 : ℤ
  M0 : ℤ
  M1 : ℤ
  M2 : ℤ
  z : List Use
  p0 : ℤ
  p1 : ℤ
  p2 : ℤ
  m : ℤ

structure LineRec where
  color : Fin 3
  κ : ℕ
  A : ℤ
  B : ℤ
  cert : Cert

/-- How the bound on the number of points is proved. -/
inductive How
  | recursion
  | seed (i : ℕ)
  | count (cert : Cert)

structure Rec where
  a : ℕ
  b : ℕ
  c : ℕ
  n : ℕ
  how : How
  r0 : Ref
  r1 : Ref
  r2 : Ref
  lines : List LineRec

/-- A bound known beforehand. -/
structure Seed where
  a : ℕ
  b : ℕ
  c : ℕ
  n : ℕ
deriving DecidableEq

def perms : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

/-- The number of points and the lines of the cell `k`, which has a `1` or is one of the first `p`
entries of the table. -/
def resolve (env : List Entry) (p : ℕ) (k : Fin 3 → ℕ) (r : Ref) : Option (ℕ × List Ln) :=
  if k 0 ≤ 1 ∨ k 1 ≤ 1 ∨ k 2 ≤ 1 then
    if 1 ≤ k 0 ∧ 1 ≤ k 1 ∧ 1 ≤ k 2 then
      some (1, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 0⟩])
    else none
  else if r.idx < p then
    match env[r.idx]? with
    | none => none
    | some e =>
      let σ := perms r.perm
      if ![e.a, e.b, e.c] (σ 0) = k 0 ∧ ![e.a, e.b, e.c] (σ 1) = k 1 ∧
          ![e.a, e.b, e.c] (σ 2) = k 2 then
        some (e.n, e.lines.map fun l => ⟨σ.symm l.color, l.A, l.B⟩)
      else none
  else none

/-- The lines that every cell has: all pairs, and the bound on the degrees. -/
def baseLines (cap : Fin 3 → ℕ) : List Ln :=
  [⟨0, -den, den⟩, ⟨0, den * cap 0, 0⟩, ⟨1, -den, den⟩, ⟨1, den * cap 1, 0⟩,
    ⟨2, -den, den⟩, ⟨2, den * cap 2, 0⟩]

def usedA (ch : Fin 3 → List Ln) (u : Use) : ℤ := (((ch u.i)[u.t]?).map Ln.A).getD 0

def usedB (ch : Fin 3 → List Ln) (u : Use) : ℤ := (((ch u.i)[u.t]?).map Ln.B).getD 0

def total (z : List Use) (i j : Fin 3) (f : Use → ℤ) : ℤ :=
  z.foldr (fun u s => if u.i = i ∧ u.j = j then u.y * f u + s else s) 0

def weights (ch : Fin 3 → List Ln) (x : Cert) : Weights where
  D := den
  A i j := total x.z i j (usedA ch)
  B i j := total x.z i j (usedB ch)
  L01 := x.L01
  L02 := x.L02
  L12 := x.L12
  M := ![x.M0, x.M1, x.M2]
  P i j := total x.z i j fun _ => 1

def usesOk (ch : Fin 3 → List Ln) (z : List Use) : Bool :=
  z.all fun u => (((ch u.i)[u.t]?).map Ln.color) == some u.j

/-- The least of the tangent bounds over the multipliers `0` and the three gradients, only
those that are `≥ 0` if `nonneg`. -/
def best (c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s : ℤ) (x : Cert) (nonneg : Bool) :
    ℤ × ℤ :=
  let t := fun Λ => tangent c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s x.p0 x.p1 x.p2 Λ x.m
  let pick := fun (acc : ℤ × ℤ) Λ =>
    if nonneg && decide (Λ < 0) then acc else if t Λ < acc.1 then (t Λ, Λ) else acc
  pick (pick (pick (t 0, 0) (x.m * l0 + 2 * q0 * x.p0 + c01 * x.p1 + c02 * x.p2))
      (x.m * l1 + 2 * q1 * x.p1 + c01 * x.p0 + c12 * x.p2))
    (x.m * l2 + 2 * q2 * x.p2 + c02 * x.p0 + c12 * x.p1)

/-- No colorings on `n` points. -/
def checkCount (ch : Fin 3 → List Ln) (cap : Fin 3 → ℕ) (n : ℕ) (x : Cert) : Bool :=
  let w := weights ch x
  let s : ℤ := (n : ℤ) - 1
  let Λ := (best 0 (w.l 0) (w.l 1) (w.l 2) (w.q 0) (w.q 1) (w.q 2) (den * x.L01) (den * x.L02)
    (den * x.L12) (cap 0) (cap 1) (cap 2) s x false).2
  usesOk ch x.z && decide w.Valid && decide (1 ≤ n) &&
    decide (0 < x.m ∧ x.p0 + x.p1 + x.p2 = x.m * s ∧
      ConcaveOnPlane (w.q 0) (w.q 1) (w.q 2) (den * x.L01) (den * x.L02) (den * x.L12) ∧
      tangent 0 (w.l 0) (w.l 1) (w.l 2) (w.q 0) (w.q 1) (w.q 2) (den * x.L01) (den * x.L02)
        (den * x.L12) (cap 0) (cap 1) (cap 2) s x.p0 x.p1 x.p2 Λ x.m < 0)

/-- The line `(r.A, r.B)` of the cell with `n` points. -/
def checkLine (ch : Fin 3 → List Ln) (cap : Fin 3 → ℕ) (n : ℕ) (r : LineRec) : Bool :=
  let x := r.cert
  let w := weights ch x
  let K : ℤ := den * r.κ
  let B : ℤ := r.κ * r.B
  let c : ℤ := -(r.κ * r.A + B)
  let l0 := w.l 0 - B + (if r.color = 0 then K else 0)
  let l1 := w.l 1 - B + (if r.color = 1 then K else 0)
  let l2 := w.l 2 - B + (if r.color = 2 then K else 0)
  let s : ℤ := (n : ℤ) - 2
  let Λ := (best c l0 l1 l2 (w.q 0) (w.q 1) (w.q 2) (den * x.L01) (den * x.L02) (den * x.L12)
    (cap 0) (cap 1) (cap 2) s x true).2
  usesOk ch x.z && decide w.Valid && decide (0 < r.κ) &&
    decide (0 < x.m ∧ 0 ≤ Λ ∧
      Concave (w.q 0) (w.q 1) (w.q 2) (den * x.L01) (den * x.L02) (den * x.L12) ∧
      tangent c l0 l1 l2 (w.q 0) (w.q 1) (w.q 2) (den * x.L01) (den * x.L02) (den * x.L12)
        (cap 0) (cap 1) (cap 2) s x.p0 x.p1 x.p2 Λ x.m ≤ 0)

def checkHow (seeds : List Seed) (r : Rec) (ch : Fin 3 → List Ln) (cap : Fin 3 → ℕ) : Bool :=
  match r.how with
  | .recursion =>
    decide (cap 0 + cap 1 + cap 2 + 2 ≤ r.n ∨ cap 0 + cap 1 + cap 2 + 1 = r.n ∧ r.n % 2 = 1 ∧
      (cap 0 % 2 = 1 ∨ cap 1 % 2 = 1 ∨ cap 2 % 2 = 1))
  | .seed i =>
    match seeds[i]? with
    | some t => decide (t.a = r.a ∧ t.b = r.b ∧ t.c = r.c ∧ t.n ≤ r.n)
    | none => false
  | .count x => checkCount ch cap r.n x

/-- Check the record of the entry number `p`. -/
def checkRec (seeds : List Seed) (env : List Entry) (p : ℕ) (r : Rec) : Bool :=
  if 2 ≤ r.a ∧ 2 ≤ r.b ∧ 2 ≤ r.c then
    match resolve env p ![r.a - 1, r.b, r.c] r.r0, resolve env p ![r.a, r.b - 1, r.c] r.r1,
        resolve env p ![r.a, r.b, r.c - 1] r.r2 with
    | some x0, some x1, some x2 =>
      let ch : Fin 3 → List Ln := ![x0.2, x1.2, x2.2]
      let cap : Fin 3 → ℕ := ![x0.1 - 1, x1.1 - 1, x2.1 - 1]
      checkHow seeds r ch cap && r.lines.all (checkLine ch cap r.n) &&
        decide (1 ≤ x0.1 ∧ 1 ≤ x1.1 ∧ 1 ≤ x2.1) &&
        decide (env[p]? = some ⟨r.a, r.b, r.c, r.n,
          baseLines cap ++ r.lines.map fun l => ⟨l.color, l.A, l.B⟩⟩)
    | _, _, _ => false
  else false

/-- Check the records of the entries number `p`, `p + 1`, ... -/
def checkFrom (seeds : List Seed) (env : List Entry) : ℕ → List Rec → Bool
  | _, [] => true
  | p, r :: rs => checkRec seeds env p r && checkFrom seeds env (p + 1) rs

/-- Every target is proved by some entry of the table. -/
def covers (env : List Entry) (targets : List Seed) : Bool :=
  targets.all fun t => env.any fun e =>
    decide (e.a = t.a ∧ e.b = t.b ∧ e.c = t.c ∧ e.n ≤ t.n)

def Seed.Good (t : Seed) : Prop := Bound ![t.a, t.b, t.c] t.n

/-- The first `p` entries of the table are true. -/
def UpTo (env : List Entry) (p : ℕ) : Prop := ∀ q < p, ∀ e, env[q]? = some e → e.Good

end

public section

/-! ### Soundness -/

lemma Line.add {r : ℕ} {k : Fin r → ℕ} {c : Fin r} {A₁ B₁ D₁ A₂ B₂ D₂ : ℤ}
    (h₁ : Line k c A₁ B₁ D₁) (h₂ : Line k c A₂ B₂ D₂) : Line k c (A₁ + A₂) (B₁ + B₂) (D₁ + D₂) := by
  intro V _ col sym S free
  have e₁ := h₁ V col sym S free
  have e₂ := h₂ V col sym S free
  linarith

lemma Line.smul {r : ℕ} {k : Fin r → ℕ} {c : Fin r} {A B D : ℤ} (y : ℕ) (h : Line k c A B D) :
    Line k c (y * A) (y * B) (y * D) := by
  intro V _ col sym S free
  have := mul_le_mul_of_nonneg_left (h V col sym S free) (Int.natCast_nonneg y)
  linarith

/-- The lines of a smaller cell, combined with the weights of the certificate. -/
lemma line_total {k : Fin 3 → ℕ} (ch : Fin 3 → List Ln) (i j : Fin 3)
    (good : ∀ l ∈ ch i, Line k l.color l.A l.B den) :
    ∀ z : List Use, usesOk ch z = true → Line k j (total z i j (usedA ch)) (total z i j (usedB ch))
      (den * total z i j fun _ => 1)
  | [], _ => by simpa [total] using Line.zero (k := k) j
  | u :: z, h => by
    have h' : (((ch u.i)[u.t]?).map Ln.color) == some u.j ∧ usesOk ch z = true := by
      simpa [usesOk] using h
    have ih := line_total ch i j good z h'.2
    by_cases e : u.i = i ∧ u.j = j
    · obtain ⟨l, hl, hc⟩ : ∃ l, (ch u.i)[u.t]? = some l ∧ l.color = u.j := by
        have := h'.1
        cases hg : (ch u.i)[u.t]? with
        | none => simp [hg] at this
        | some l => exact ⟨l, rfl, by simpa [hg] using this⟩
      have lg : Line k j l.A l.B den := by
        have := good l (by rw [← e.1]; exact List.mem_of_getElem? hl)
        rwa [hc, e.2] at this
      have a : usedA ch u = l.A := by simp [usedA, hl]
      have b : usedB ch u = l.B := by simp [usedB, hl]
      have := Line.add (Line.smul u.y lg) ih
      have t : ∀ f : Use → ℤ, total (u :: z) i j f = u.y * f u + total z i j f := by
        intro f
        simp [total, e]
      rw [t, t, t, a, b]
      have d : den * (u.y * 1 + total z i j fun _ => 1) =
          u.y * den + den * total z i j fun _ => 1 := by ring
      rw [d]
      exact this
    · have t : ∀ f : Use → ℤ, total (u :: z) i j f = total z i j f := by
        intro f
        simp [total, e]
      rw [t, t, t]
      exact ih

lemma Bound.ofPerm {n : ℕ} {k k' : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3)) (e : ∀ j, k' (σ j) = k j)
    (h : Bound k' n) : Bound k n := by
  refine perm σ.symm ?_
  have : k ∘ σ.symm = k' := by
    funext j
    rw [Function.comp_apply, ← e, Equiv.apply_symm_apply]
  rwa [this]

lemma Line.ofPerm {k k' : Fin 3 → ℕ} {c : Fin 3} {A B D : ℤ} (σ : Equiv.Perm (Fin 3))
    (e : ∀ j, k' (σ j) = k j) (h : Line k' c A B D) : Line k (σ.symm c) A B D := by
  refine Line.perm σ.symm ?_
  have : k ∘ σ.symm = k' := by
    funext j
    rw [Function.comp_apply, ← e, Equiv.apply_symm_apply]
  rwa [this]

lemma resolve_good {env : List Entry} {p : ℕ} (good : UpTo env p) {k : Fin 3 → ℕ} {r : Ref}
    {x : ℕ × List Ln} (h : resolve env p k r = some x) :
    Bound k x.1 ∧ ∀ l ∈ x.2, Line k l.color l.A l.B den := by
  unfold resolve at h
  split_ifs at h with h1 h2 h4
  · obtain rfl := Option.some.inj h
    obtain ⟨i, hi⟩ : ∃ i, k i ≤ 1 := by
      rcases h1 with h1 | h1 | h1
      exacts [⟨0, h1⟩, ⟨1, h1⟩, ⟨2, h1⟩]
    exact ⟨one i hi, fun l _ => Line.empty i _ hi _ _ _⟩
  · cases hg : env[r.idx]? with
    | none => simp [hg] at h
    | some e =>
      simp only [hg] at h
      split_ifs at h with h3
      obtain rfl := Option.some.inj h
      have ge := good r.idx h4 e hg
      have eq : ∀ j, ![e.a, e.b, e.c] (perms r.perm j) = k j := by
        intro j
        fin_cases j
        exacts [h3.1, h3.2.1, h3.2.2]
      refine ⟨Bound.ofPerm _ eq ge.1, fun l hl => ?_⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact Line.ofPerm _ eq (ge.2 l' hl')

section
variable {k : Fin 3 → ℕ} (hk : ∀ i, 1 ≤ k i) {ch : Fin 3 → List Ln} {cap : Fin 3 → ℕ}
  (caps : ∀ i, Bound (Function.update k i (k i - 1)) (cap i + 1))
  (lines : ∀ i, ∀ l ∈ ch i, Line (Function.update k i (k i - 1)) l.color l.A l.B den)
include hk caps lines

lemma checkCount_good {n : ℕ} {x : Cert} (h : checkCount ch cap n x = true) : Bound k n := by
  unfold checkCount at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hv⟩, hn⟩, cert⟩ := h
  refine bound_of_neg (weights ch x) hv hk caps (fun i j => ?_) hn
    fun d0 d1 d2 a0 b0 a1 b1 a2 b2 hs => ?_
  · exact line_total ch i j (lines i) x.z hu
  · have := quad_eq (c := 0) (s := (n : ℤ) - 1) _ _ _ _ _ cert a0 b0 a1 b1 a2 b2 hs
    unfold Weights.F
    have e : (weights ch x).D = den ∧ (weights ch x).L01 = x.L01 ∧
        (weights ch x).L02 = x.L02 ∧ (weights ch x).L12 = x.L12 := ⟨rfl, rfl, rfl, rfl⟩
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
    linarith

lemma checkLine_good {n : ℕ} {r : LineRec} (bound : Bound k n)
    (h : checkLine ch cap n r = true) : Line k r.color r.A r.B den := by
  unfold checkLine at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hv⟩, hκ⟩, cert⟩ := h
  have hK : (0 : ℤ) < den * r.κ := mul_pos (by decide) (by exact_mod_cast hκ)
  refine Line.weaken (A := r.κ * r.A) (B := r.κ * r.B) (D := den * r.κ) ?_ hK (by decide)
    (le_of_eq (by ring)) (le_of_eq (by ring))
  refine line_of_le (weights ch r.cert) hv hk caps
    (fun i j => line_total ch i j (lines i) _ hu) bound r.color _ _ _
    fun d0 d1 d2 a0 b0 a1 b1 a2 b2 hs => ?_
  have q := quad_le _ _ _ _ _ cert a0 b0 a1 b1 a2 b2 hs
  have e : (weights ch r.cert).D = den ∧ (weights ch r.cert).L01 = r.cert.L01 ∧
      (weights ch r.cert).L02 = r.cert.L02 ∧ (weights ch r.cert).L12 = r.cert.L12 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have pick : den * r.κ * ![d0, d1, d2] r.color =
      (if r.color = 0 then den * r.κ else 0) * d0 + (if r.color = 1 then den * r.κ else 0) * d1 +
        (if r.color = 2 then den * r.κ else 0) * d2 := by
    generalize r.color = c
    fin_cases c <;> simp
  rw [pick]
  unfold Weights.F
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  linarith

end

lemma checkRec_good {seeds : List Seed} (sg : ∀ t ∈ seeds, t.Good) {env : List Entry} {p : ℕ}
    (good : UpTo env p) {r : Rec} (h : checkRec seeds env p r = true) :
    ∀ e, env[p]? = some e → e.Good := by
  unfold checkRec at h
  split_ifs at h with h2
  cases e0 : resolve env p ![r.a - 1, r.b, r.c] r.r0 with
  | none => simp [e0] at h
  | some x0 =>
  cases e1 : resolve env p ![r.a, r.b - 1, r.c] r.r1 with
  | none => simp [e0, e1] at h
  | some x1 =>
  cases e2 : resolve env p ![r.a, r.b, r.c - 1] r.r2 with
  | none => simp [e0, e1, e2] at h
  | some x2 =>
  simp only [e0, e1, e2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨how, lns⟩, p0, p1, p2⟩, entry⟩ := h
  set k : Fin 3 → ℕ := ![r.a, r.b, r.c] with hkdef
  set ch : Fin 3 → List Ln := ![x0.2, x1.2, x2.2] with hch
  set cap : Fin 3 → ℕ := ![x0.1 - 1, x1.1 - 1, x2.1 - 1] with hcap
  have hk : ∀ i, 1 ≤ k i := by
    intro i
    fin_cases i <;> simp [hkdef] <;> omega
  have u0 : Function.update k 0 (k 0 - 1) = ![r.a - 1, r.b, r.c] := by
    funext i
    fin_cases i <;> rfl
  have u1 : Function.update k 1 (k 1 - 1) = ![r.a, r.b - 1, r.c] := by
    funext i
    fin_cases i <;> rfl
  have u2 : Function.update k 2 (k 2 - 1) = ![r.a, r.b, r.c - 1] := by
    funext i
    fin_cases i <;> rfl
  have g0 := resolve_good good e0
  have g1 := resolve_good good e1
  have g2 := resolve_good good e2
  have caps : ∀ i, Bound (Function.update k i (k i - 1)) (cap i + 1) := by
    intro i
    fin_cases i
    · show Bound (Function.update k 0 (k 0 - 1)) (x0.1 - 1 + 1)
      rw [u0, Nat.sub_add_cancel p0]
      exact g0.1
    · show Bound (Function.update k 1 (k 1 - 1)) (x1.1 - 1 + 1)
      rw [u1, Nat.sub_add_cancel p1]
      exact g1.1
    · show Bound (Function.update k 2 (k 2 - 1)) (x2.1 - 1 + 1)
      rw [u2, Nat.sub_add_cancel p2]
      exact g2.1
  have lines : ∀ i, ∀ l ∈ ch i, Line (Function.update k i (k i - 1)) l.color l.A l.B den := by
    intro i
    fin_cases i
    · show ∀ l ∈ x0.2, Line (Function.update k 0 (k 0 - 1)) l.color l.A l.B den
      rw [u0]
      exact g0.2
    · show ∀ l ∈ x1.2, Line (Function.update k 1 (k 1 - 1)) l.color l.A l.B den
      rw [u1]
      exact g1.2
    · show ∀ l ∈ x2.2, Line (Function.update k 2 (k 2 - 1)) l.color l.A l.B den
      rw [u2]
      exact g2.2
  have bound : Bound k r.n := by
    unfold checkHow at how
    cases hw : r.how with
    | recursion =>
      simp only [hw, decide_eq_true_eq] at how
      refine RamseyCounting.step hk caps ?_
      have e : (∃ c, cap c % 2 = 1) ↔ cap 0 % 2 = 1 ∨ cap 1 % 2 = 1 ∨ cap 2 % 2 = 1 := by
        simp [Fin.exists_fin_succ]
      rw [e, Fin.sum_univ_three]
      exact how
    | seed i =>
      simp only [hw] at how
      cases hs : seeds[i]? with
      | none => simp [hs] at how
      | some t =>
        simp only [hs, decide_eq_true_eq] at how
        obtain ⟨ea, eb, ec, en⟩ := how
        have := sg t (List.mem_of_getElem? hs)
        unfold Seed.Good at this
        rw [ea, eb, ec] at this
        exact this.mono en
    | count x =>
      simp only [hw] at how
      exact checkCount_good hk caps lines how
  intro e he
  rw [entry] at he
  obtain rfl := Option.some.inj he
  refine ⟨bound, fun l hl => ?_⟩
  rcases List.mem_append.1 hl with hl | hl
  · have triv : ∀ c : Fin 3, Line k c (-den) den den := fun c =>
      Line.conv (Line.smul 10000000 (Line.trivial c)) rfl rfl rfl
    have cp : ∀ c : Fin 3, Line k c (den * cap c) 0 den := fun c =>
      Line.conv (Line.smul 10000000 (Line.cap (hk c) (caps c))) rfl rfl rfl
    simp only [baseLines, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [triv 0, cp 0, triv 1, cp 1, triv 2, cp 2]
  · obtain ⟨lr, hlr, rfl⟩ := List.mem_map.1 hl
    exact checkLine_good hk caps lines bound (lns lr hlr)

lemma checkFrom_good {seeds : List Seed} (sg : ∀ t ∈ seeds, t.Good) (env : List Entry) :
    ∀ (rs : List Rec) (p : ℕ), UpTo env p → checkFrom seeds env p rs = true →
      UpTo env (p + rs.length)
  | [], p, good, _ => by simpa using good
  | r :: rs, p, good, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    have next : UpTo env (p + 1) := by
      intro q hq e he
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact good q hq e he
      · exact checkRec_good sg good h.1 e he
    have := checkFrom_good sg env rs (p + 1) next h.2
    rwa [List.length_cons, Nat.add_comm rs.length, ← Nat.add_assoc]

theorem upTo_zero (env : List Entry) : UpTo env 0 := fun q h => absurd h (Nat.not_lt_zero q)

/-- One part of a table. -/
theorem upTo_step {seeds : List Seed} (sg : ∀ t ∈ seeds, t.Good) {env : List Entry} {p q : ℕ}
    (good : UpTo env p) {rs : List Rec} (h : checkFrom seeds env p rs = true)
    (e : p + rs.length = q) : UpTo env q :=
  e ▸ checkFrom_good sg env rs p good h

/-- Every target covered by a table of true entries is true. -/
theorem covers_good {env : List Entry} {n : ℕ} (good : UpTo env n) (len : env.length = n)
    {targets : List Seed} (h : covers env targets = true) : ∀ t ∈ targets, t.Good := by
  intro t ht
  obtain ⟨e, he, hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 h t ht)
  rw [decide_eq_true_eq] at hd
  obtain ⟨ea, eb, ec, le⟩ := hd
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 he
  have := (good q (len ▸ hq) _ (List.getElem?_eq_getElem hq)).1
  rw [ea, eb, ec] at this
  exact this.mono le

end

end LeapsInBounds.Proofs.RamseyCounting
