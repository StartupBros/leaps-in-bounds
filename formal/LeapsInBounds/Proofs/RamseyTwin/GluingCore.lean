import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.RamseyTwin.BitmaskCore

/-!
# TwinGluingCore — Pure-Kernel Formal Proof of the Twin-Partition Gluing Theorem

Zero external dependencies (no Mathlib, no Batteries), zero `sorry`, zero `native_decide`,
standard Lean core axioms only.

Given:
  * `G` on `Fin nG` symmetric, irreflexive, no red `K_r`, no blue `K_s` (`r ≥ 2`, `s ≥ 1`),
  * `H` on `Fin nH` symmetric, irreflexive, no blue `K_3`,
  * `embS : Fin m → Fin nG` injective embedding of a blue-triangle-free subset `S ⊆ V(G)`,
  * bipartite red-edge functions `edgeU edgeW : Fin m → Fin nH → Bool` between `(U, W)` and `H`,
  such that:
  1. The `(2m + nH)`-vertex core graph `(U ⊔ W) ⊔ H` has no red `K_r`,
  2. For each `i : Fin m`, the non-covered set `C_i = {h : ¬edgeU i h ∧ ¬edgeW i h}` is a red clique in `H`,
  3. For each `h : Fin nH`, the non-covering set `Bad(h) = {i : ¬edgeU i h ∧ ¬edgeW i h}` is a red clique in `S`,

then the explicit glued graph `twinGlue` on `nG + m + nH` vertices is symmetric, irreflexive,
has no red `K_r`, and has no blue `K_{s + 2}` — certifying `R(r, s + 2) ≥ nG + m + nH + 1`.
-/

namespace LeapsInBounds.Proofs.RamseyTwin


inductive TwinTag (nG m nH : Nat) where
  | inG (u : Fin nG) : TwinTag nG m nH
  | inW (i : Fin m)  : TwinTag nG m nH
  | inH (h : Fin nH) : TwinTag nG m nH
  deriving DecidableEq

def tagOf {nG m nH : Nat} (x : Fin (nG + m + nH)) : TwinTag nG m nH :=
  if h1 : x.val < nG then
    .inG ⟨x.val, h1⟩
  else if h2 : x.val < nG + m then
    .inW ⟨x.val - nG, by omega⟩
  else
    .inH ⟨x.val - (nG + m), by omega⟩

theorem tagOf_inj {nG m nH : Nat} {x y : Fin (nG + m + nH)}
    (h : tagOf x = tagOf y) : x = y := by
  unfold tagOf at h
  by_cases hx1 : x.val < nG <;> by_cases hy1 : y.val < nG
  · simp only [hx1, hy1, ↓reduceDIte] at h
    injection h with h'; exact Fin.ext (Fin.mk.inj h')
  · by_cases hy2 : y.val < nG + m
    · simp only [hx1, hy1, hy2, ↓reduceDIte] at h; cases h
    · simp only [hx1, hy1, hy2, ↓reduceDIte] at h; cases h
  · by_cases hx2 : x.val < nG + m
    · simp only [hx1, hx2, hy1, ↓reduceDIte] at h; cases h
    · simp only [hx1, hx2, hy1, ↓reduceDIte] at h; cases h
  · by_cases hx2 : x.val < nG + m <;> by_cases hy2 : y.val < nG + m
    · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at h
      injection h with h'; have hv := Fin.mk.inj h'; exact Fin.ext (by omega)
    · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at h; cases h
    · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at h; cases h
    · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at h
      injection h with h'; have hv := Fin.mk.inj h'; exact Fin.ext (by omega)

/-- Decidable lookup: find `i : Fin m` such that `embS i = u`, if any. -/
def findEmbGo {nG m : Nat} (embS : Fin m → Fin nG) (u : Fin nG) : (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    if embS ⟨k, hk⟩ == u then some ⟨k, hk⟩
    else findEmbGo embS u k (Nat.le_of_lt hk)

def findEmb {nG m : Nat} (embS : Fin m → Fin nG) (u : Fin nG) : Option (Fin m) :=
  findEmbGo embS u m (Nat.le_refl m)

private theorem findEmbGo_some {nG m : Nat} (embS : Fin m → Fin nG) (u : Fin nG) :
    ∀ (k : Nat) (hk : k ≤ m) (i : Fin m), findEmbGo embS u k hk = some i → embS i = u
  | 0, _, _, h => by cases h
  | k + 1, hk, i, h => by
    unfold findEmbGo at h
    split at h
    · next heq => cases h; exact eq_of_beq heq
    · exact findEmbGo_some embS u k (Nat.le_of_lt hk) i h

private theorem findEmbGo_none {nG m : Nat} (embS : Fin m → Fin nG) (u : Fin nG) :
    ∀ (k : Nat) (hk : k ≤ m), findEmbGo embS u k hk = none → ∀ i : Fin m, i.val < k → embS i ≠ u
  | 0, _, _, _, hi => by omega
  | k + 1, hk, h, i, hi => by
    unfold findEmbGo at h
    split at h
    · cases h
    · next hne =>
      by_cases hik : i.val = k
      · have hieq : i = ⟨k, hk⟩ := Fin.ext hik
        subst hieq
        intro heq; exact absurd (beq_iff_eq.mpr heq) hne
      · exact findEmbGo_none embS u k (Nat.le_of_lt hk) h i (by omega)

theorem findEmb_some {nG m : Nat} (embS : Fin m → Fin nG) (u : Fin nG) (i : Fin m)
    (h : findEmb embS u = some i) : embS i = u :=
  findEmbGo_some embS u m (Nat.le_refl m) i h

theorem findEmb_of_eq {nG m : Nat} (embS : Fin m → Fin nG)
    (hinj : ∀ i j, embS i = embS j → i = j) (i : Fin m) :
    findEmb embS (embS i) = some i := by
  cases hf : findEmb embS (embS i) with
  | none =>
    exact absurd rfl (findEmbGo_none embS (embS i) m (Nat.le_refl m) hf i i.isLt)
  | some j =>
    have heq := findEmb_some embS (embS i) j hf
    exact congrArg some (hinj j i heq)

/-- Adjacency on tagged vertices of the Twin-Partition Glued graph. -/
def twinAdjTag {nG m nH : Nat}
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool) :
    TwinTag nG m nH → TwinTag nG m nH → Bool
  | .inG u, .inG u' => adjG u u'
  | .inW i, .inW j  => adjG (embS i) (embS j)
  | .inG u, .inW j  => adjG u (embS j)
  | .inW i, .inG u  => adjG (embS i) u
  | .inH h, .inH h' => adjH h h'
  | .inW i, .inH h  => edgeW i h
  | .inH h, .inW i  => edgeW i h
  | .inG u, .inH h  => match findEmb embS u with | some i => edgeU i h | none => false
  | .inH h, .inG u  => match findEmb embS u with | some i => edgeU i h | none => false

/-- The explicit Twin-Partition Glued graph on `nG + m + nH` vertices. -/
def twinGlue (nG m nH : Nat)
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (x y : Fin (nG + m + nH)) : Bool :=
  twinAdjTag adjG adjH embS edgeU edgeW (tagOf x) (tagOf y)

/-- The `(m + m + nH)`-vertex core subgraph `(U ⊔ W) ⊔ H`. -/
def coreTagOf {m nH : Nat} (x : Fin (m + m + nH)) : TwinTag m m nH :=
  tagOf x

def twinCore (nG m nH : Nat)
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (x y : Fin (m + m + nH)) : Bool :=
  match coreTagOf x, coreTagOf y with
  | .inG i, .inG j => adjG (embS i) (embS j)
  | .inG i, .inW j => adjG (embS i) (embS j)
  | .inW i, .inG j => adjG (embS i) (embS j)
  | .inW i, .inW j => adjG (embS i) (embS j)
  | .inH h, .inH h' => adjH h h'
  | .inG i, .inH h => edgeU i h
  | .inH h, .inG i => edgeU i h
  | .inW i, .inH h => edgeW i h
  | .inH h, .inW i => edgeW i h

theorem twinGlue_isSymmIrr (nG m nH : Nat)
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (hG : IsSymmIrr nG adjG)
    (hH : IsSymmIrr nH adjH) :
    IsSymmIrr (nG + m + nH) (twinGlue nG m nH adjG adjH embS edgeU edgeW) := by
  constructor
  · intro x; unfold twinGlue
    cases tagOf x with
    | inG u => exact hG.1 u
    | inW i => exact hG.1 (embS i)
    | inH h => exact hH.1 h
  · intro x y; unfold twinGlue
    cases tagOf x <;> cases tagOf y <;> simp only [twinAdjTag]
    · exact hG.2 _ _
    · exact hG.2 _ _
    · exact hG.2 _ _
    · exact hG.2 _ _
    · exact hH.2 _ _

/-! ### Part 1: Red-Clique Exclusion via Core Reduction -/

private def findPred {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    if p ⟨k, hk⟩ then some ⟨k, hk⟩
    else findPred p k (Nat.le_of_lt hk)

private theorem findPred_some {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n) (i : Fin n), findPred p k hk = some i → p i = true
  | 0, _, _, h => by cases h
  | k + 1, hk, i, h => by
    unfold findPred at h
    split at h
    · next hp => cases h; exact hp
    · exact findPred_some p k (Nat.le_of_lt hk) i h

private theorem findPred_none {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), findPred p k hk = none → ∀ i : Fin n, i.val < k → p i = false
  | 0, _, _, _, hi => by omega
  | k + 1, hk, h, i, hi => by
    unfold findPred at h
    split at h
    · cases h
    · next hp =>
      by_cases hik : i.val = k
      · have hieq : i = ⟨k, hk⟩ := Fin.ext hik; subst hieq
        cases hpi : p ⟨k, hk⟩
        · rfl
        · exact absurd hpi hp
      · exact findPred_none p k (Nat.le_of_lt hk) h i (by omega)

theorem twinGlue_no_red_clique (nG m nH r : Nat)
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (hr : r ≥ 1)
    (hG_sym : IsSymmIrr nG adjG)
    (hEmb_inj : ∀ i j, embS i = embS j → i = j)
    (hG_noK : ¬ HasMonoClique nG r adjG true)
    (hCore_noK : ¬ HasMonoClique (m + m + nH) r (twinCore nG m nH adjG adjH embS edgeU edgeW) true) :
    ¬ HasMonoClique (nG + m + nH) r (twinGlue nG m nH adjG adjH embS edgeU edgeW) true := by
  rintro ⟨f, hfinj, hfadj⟩
  let isInH : Fin r → Bool := fun p => match tagOf (f p) with | .inH _ => true | _ => false
  cases hfindH : findPred isInH r (Nat.le_refl r) with
  | none =>
    have hnoH : ∀ p : Fin r, isInH p = false := fun p => findPred_none isInH r (Nat.le_refl r) hfindH p p.isLt
    have h0lt : 0 < r := by omega
    have hneG : Fin nG := by
      cases h0 : tagOf (f ⟨0, h0lt⟩) with
      | inG u => exact u
      | inW i => exact embS i
      | inH _ => have hc := hnoH ⟨0, h0lt⟩; simp only [isInH, h0] at hc; cases hc
    let projG : Fin r → Fin nG := fun p =>
      match tagOf (f p) with
      | .inG u => u
      | .inW i => embS i
      | .inH _ => hneG
    apply hG_noK
    refine ⟨projG, ?_, ?_⟩
    · intro p q hpq heq
      have hpH := hnoH p; have hqH := hnoH q
      have hadj := hfadj p q hpq; unfold twinGlue at hadj
      cases htp : tagOf (f p) with
      | inH _ => simp only [isInH, htp] at hpH; cases hpH
      | inG u =>
        cases htq : tagOf (f q) with
        | inH _ => simp only [isInH, htq] at hqH; cases hqH
        | inG u' =>
          simp only [projG, htp, htq] at heq
          exact hfinj p q hpq (tagOf_inj (by rw [htp, htq, heq]))
        | inW j =>
          simp only [projG, htp, htq] at heq
          rw [htp, htq] at hadj; simp only [twinAdjTag] at hadj
          rw [heq, hG_sym.1] at hadj; cases hadj
      | inW i =>
        cases htq : tagOf (f q) with
        | inH _ => simp only [isInH, htq] at hqH; cases hqH
        | inG u' =>
          simp only [projG, htp, htq] at heq
          rw [htp, htq] at hadj; simp only [twinAdjTag] at hadj
          rw [heq, hG_sym.1] at hadj; cases hadj
        | inW j =>
          simp only [projG, htp, htq] at heq
          have hij := hEmb_inj i j heq
          exact hfinj p q hpq (tagOf_inj (by rw [htp, htq, hij]))
    · intro p q hpq
      have hpH := hnoH p; have hqH := hnoH q
      have hadj := hfadj p q hpq; unfold twinGlue at hadj
      cases htp : tagOf (f p) with
      | inH _ => simp only [isInH, htp] at hpH; cases hpH
      | inG u =>
        cases htq : tagOf (f q) with
        | inH _ => simp only [isInH, htq] at hqH; cases hqH
        | inG u' => simp only [projG, htp, htq]; rw [htp, htq] at hadj; exact hadj
        | inW j => simp only [projG, htp, htq]; rw [htp, htq] at hadj; exact hadj
      | inW i =>
        cases htq : tagOf (f q) with
        | inH _ => simp only [isInH, htq] at hqH; cases hqH
        | inG u' => simp only [projG, htp, htq]; rw [htp, htq] at hadj; exact hadj
        | inW j => simp only [projG, htp, htq]; rw [htp, htq] at hadj; exact hadj
  | some b =>
    have hbH : isInH b = true := findPred_some isInH r (Nat.le_refl r) b hfindH
    cases htb : tagOf (f b) with
    | inG _ => simp only [isInH, htb] at hbH; cases hbH
    | inW _ => simp only [isInH, htb] at hbH; cases hbH
    | inH hb_v =>
      -- Every vertex of f lies in the core: if inG u, then u ~ hb_v forces findEmb embS u = some i!
      have hG_in_S : ∀ p : Fin r, ∀ u : Fin nG, tagOf (f p) = .inG u → ∃ i : Fin m, findEmb embS u = some i := by
        intro p u htp
        have hpb : p ≠ b := by intro hEq; subst hEq; rw [htp] at htb; cases htb
        have hadj := hfadj p b hpb; unfold twinGlue at hadj; rw [htp, htb] at hadj
        simp only [twinAdjTag] at hadj
        cases hf : findEmb embS u with
        | none => rw [hf] at hadj; cases hadj
        | some i => exact ⟨i, rfl⟩
      let embedCore : Fin r → Fin (m + m + nH) := fun p =>
        match tagOf (f p) with
        | .inG u =>
          match findEmb embS u with
          | some i => ⟨i.val, by omega⟩
          | none => ⟨m + m + hb_v.val, by omega⟩
        | .inW i => ⟨m + i.val, by omega⟩
        | .inH h => ⟨m + m + h.val, by omega⟩
      have htagCore : ∀ p : Fin r,
          match tagOf (f p) with
          | .inG u => ∃ i : Fin m, findEmb embS u = some i ∧ embS i = u ∧ coreTagOf (embedCore p) = .inG i
          | .inW i => coreTagOf (embedCore p) = .inW i
          | .inH h => coreTagOf (embedCore p) = .inH h := by
        intro p
        cases htp : tagOf (f p) with
        | inG u =>
          obtain ⟨i, hi⟩ := hG_in_S p u htp
          refine ⟨i, hi, findEmb_some embS u i hi, ?_⟩
          unfold coreTagOf tagOf
          simp only [embedCore, htp, hi, i.isLt, ↓reduceDIte]
        | inW i =>
          unfold coreTagOf tagOf
          have h1 : ¬ (m + i.val < m) := by omega
          have h2 : m + i.val < m + m := by omega
          simp only [embedCore, htp, h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | inH h =>
          unfold coreTagOf tagOf
          have h1 : ¬ (m + m + h.val < m) := by omega
          have h2 : ¬ (m + m + h.val < m + m) := by omega
          simp only [embedCore, htp, h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      apply hCore_noK
      refine ⟨embedCore, ?_, ?_⟩
      · intro p q hpq heq
        have hcp := htagCore p; have hcq := htagCore q
        have htc : coreTagOf (embedCore p) = coreTagOf (embedCore q) := congrArg coreTagOf heq
        cases htp : tagOf (f p) <;> cases htq : tagOf (f q)
        · rw [htp] at hcp; rw [htq] at hcq
          rcases hcp with ⟨i, _, hiu, hti⟩; rcases hcq with ⟨j, _, hju, htj⟩
          rw [hti, htj] at htc; injection htc with hij
          have huu : _ = _ := hiu.symm.trans ((congrArg embS hij).trans hju)
          exact hfinj p q hpq (tagOf_inj (by rw [htp, htq, huu]))
        · rw [htp] at hcp; rw [htq] at hcq
          rcases hcp with ⟨i, _, _, hti⟩; rw [hti, hcq] at htc; cases htc
        · rw [htp] at hcp; rw [htq] at hcq
          rcases hcp with ⟨i, _, _, hti⟩; rw [hti, hcq] at htc; cases htc
        · rw [htp] at hcp; rw [htq] at hcq
          rcases hcq with ⟨j, _, _, htj⟩; rw [hcp, htj] at htc; cases htc
        · rw [htp] at hcp; rw [htq] at hcq
          rw [hcp, hcq] at htc; injection htc with hij
          exact hfinj p q hpq (tagOf_inj (by rw [htp, htq, hij]))
        · rw [htp] at hcp; rw [htq] at hcq
          rw [hcp, hcq] at htc; cases htc
        · rw [htp] at hcp; rw [htq] at hcq
          rcases hcq with ⟨j, _, _, htj⟩; rw [hcp, htj] at htc; cases htc
        · rw [htp] at hcp; rw [htq] at hcq
          rw [hcp, hcq] at htc; cases htc
        · rw [htp] at hcp; rw [htq] at hcq
          rw [hcp, hcq] at htc; injection htc with hh
          exact hfinj p q hpq (tagOf_inj (by rw [htp, htq, hh]))
      · intro p q hpq
        have hadj := hfadj p q hpq; unfold twinGlue at hadj
        have hcp := htagCore p; have hcq := htagCore q
        unfold twinCore
        cases htp : tagOf (f p) <;> cases htq : tagOf (f q)
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rcases hcp with ⟨i, _, hiu, hti⟩; rcases hcq with ⟨j, _, hju, htj⟩
          rw [hti, htj]; dsimp only; simp only [twinAdjTag] at hadj; rw [hiu, hju]; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rcases hcp with ⟨i, _, hiu, hti⟩
          rw [hti, hcq]; dsimp only; simp only [twinAdjTag] at hadj; rw [hiu]; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rcases hcp with ⟨i, hi, _, hti⟩
          rw [hti, hcq]; dsimp only; simp only [twinAdjTag, hi] at hadj; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rcases hcq with ⟨j, _, hju, htj⟩
          rw [hcp, htj]; dsimp only; simp only [twinAdjTag] at hadj; rw [hju]; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rw [hcp, hcq]; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rw [hcp, hcq]; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rcases hcq with ⟨j, hj, _, htj⟩
          rw [hcp, htj]; dsimp only; simp only [twinAdjTag, hj] at hadj; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rw [hcp, hcq]; exact hadj
        · rw [htp] at hcp; rw [htq] at hcq; rw [htp, htq] at hadj
          rw [hcp, hcq]; exact hadj

/-! ### Part 2: Blue-Clique (Independent-Set) Exclusion (`K_{s + 2}`) -/

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter p xs h.2⟩
    · exact nodup_filter p xs h.2

private theorem nodup_map_inj {α β : Type} (g : α → β) (hg : ∀ x y, g x = g y → x = y) :
    ∀ l : List α, l.Nodup → (l.map g).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj g hg xs h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
    have hxy := hg y x hgy; subst hxy; exact h.1 hy

private theorem nodup_append {α : Type} :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∉ l2) → (l1 ++ l2).Nodup
  | [], l2, _, h2, _ => h2
  | x :: xs, l2, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, nodup_append xs l2 h1.2 h2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hxs | hl2
    · exact h1.1 hxs
    · exact hdisj x List.mem_cons_self hl2

private theorem nodup_get_inj {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, i, j, heq => by
    rw [List.nodup_cons] at hnd
    cases i with | mk iv hi => cases j with | mk jv hj =>
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ j' =>
        simp only [List.get] at heq
        have hm : xs.get ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ∈ xs := List.get_mem xs _
        rw [← heq] at hm; exact absurd hm hnd.1
    | succ i' =>
      cases jv with
      | zero =>
        simp only [List.get] at heq
        have hm : xs.get ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ∈ xs := List.get_mem xs _
        rw [heq] at hm; exact absurd hm hnd.1
      | succ j' =>
        simp only [List.get] at heq
        have hsub := nodup_get_inj xs hnd.2 ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ heq
        exact Fin.ext (congrArg Nat.succ (Fin.mk.inj hsub))

private theorem length_filter_partition {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_partition p xs
    simp only [List.filter, List.length_cons]
    cases p x <;> simp <;> omega

private theorem blue_list_lt {N s : Nat} (adj : Fin N → Fin N → Bool)
    (hNoI : ¬ HasMonoClique N s adj false)
    (L : List (Fin N)) (hnd : L.Nodup)
    (hblue : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → adj u v = false) :
    L.length < s := by
  by_cases hlt : L.length < s
  · exact hlt
  · exfalso; apply hNoI
    let g : Fin s → Fin N := fun i => L.get ⟨i.val, by omega⟩
    refine ⟨g, ?_, ?_⟩
    · intro i j hij heq
      have hidx := nodup_get_inj L hnd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ heq
      exact hij (Fin.ext (Fin.mk.inj hidx))
    · intro i j hij
      have hne : g i ≠ g j := fun heq => hij (Fin.ext (Fin.mk.inj (nodup_get_inj L hnd _ _ heq)))
      exact hblue (g i) (List.get_mem L _) (g j) (List.get_mem L _) hne

private def extractG {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    List (Fin k) → List (Fin nG)
  | [] => []
  | p :: ps => match tagOf (f p) with | .inG u => u :: extractG f ps | _ => extractG f ps

private def extractW {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    List (Fin k) → List (Fin m)
  | [] => []
  | p :: ps => match tagOf (f p) with | .inW i => i :: extractW f ps | _ => extractW f ps

private def extractH {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    List (Fin k) → List (Fin nH)
  | [] => []
  | p :: ps => match tagOf (f p) with | .inH h => h :: extractH f ps | _ => extractH f ps

private theorem extractG_mem {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    ∀ (l : List (Fin k)) (u : Fin nG), u ∈ extractG f l ↔ ∃ p ∈ l, tagOf (f p) = .inG u
  | [], _ => by simp [extractG]
  | p :: ps, u => by
    simp only [extractG]
    cases htp : tagOf (f p) with
    | inG u' =>
      rw [List.mem_cons, extractG_mem f ps u]
      constructor
      · rintro (rfl | ⟨q, hq, ht⟩)
        · exact ⟨p, List.mem_cons_self, htp⟩
        · exact ⟨q, List.mem_cons_of_mem p hq, ht⟩
      · rintro ⟨q, hq, ht⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [htp] at ht; injection ht with h; exact Or.inl h.symm
        · exact Or.inr ⟨q, hq', ht⟩
    | inW _ =>
      rw [extractG_mem f ps u]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, List.mem_cons_of_mem p hq, ht⟩,
             fun ⟨q, hq, ht⟩ => by rcases List.mem_cons.mp hq with rfl | hq'; rw [htp] at ht; cases ht; exact ⟨q, hq', ht⟩⟩
    | inH _ =>
      rw [extractG_mem f ps u]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, List.mem_cons_of_mem p hq, ht⟩,
             fun ⟨q, hq, ht⟩ => by rcases List.mem_cons.mp hq with rfl | hq'; rw [htp] at ht; cases ht; exact ⟨q, hq', ht⟩⟩

private theorem extractW_mem {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    ∀ (l : List (Fin k)) (i : Fin m), i ∈ extractW f l ↔ ∃ p ∈ l, tagOf (f p) = .inW i
  | [], _ => by simp [extractW]
  | p :: ps, i => by
    simp only [extractW]
    cases htp : tagOf (f p) with
    | inW i' =>
      rw [List.mem_cons, extractW_mem f ps i]
      constructor
      · rintro (rfl | ⟨q, hq, ht⟩)
        · exact ⟨p, List.mem_cons_self, htp⟩
        · exact ⟨q, List.mem_cons_of_mem p hq, ht⟩
      · rintro ⟨q, hq, ht⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [htp] at ht; injection ht with h; exact Or.inl h.symm
        · exact Or.inr ⟨q, hq', ht⟩
    | inG _ =>
      rw [extractW_mem f ps i]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, List.mem_cons_of_mem p hq, ht⟩,
             fun ⟨q, hq, ht⟩ => by rcases List.mem_cons.mp hq with rfl | hq'; rw [htp] at ht; cases ht; exact ⟨q, hq', ht⟩⟩
    | inH _ =>
      rw [extractW_mem f ps i]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, List.mem_cons_of_mem p hq, ht⟩,
             fun ⟨q, hq, ht⟩ => by rcases List.mem_cons.mp hq with rfl | hq'; rw [htp] at ht; cases ht; exact ⟨q, hq', ht⟩⟩

private theorem extractH_mem {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    ∀ (l : List (Fin k)) (h : Fin nH), h ∈ extractH f l ↔ ∃ p ∈ l, tagOf (f p) = .inH h
  | [], _ => by simp [extractH]
  | p :: ps, h => by
    simp only [extractH]
    cases htp : tagOf (f p) with
    | inH h' =>
      rw [List.mem_cons, extractH_mem f ps h]
      constructor
      · rintro (rfl | ⟨q, hq, ht⟩)
        · exact ⟨p, List.mem_cons_self, htp⟩
        · exact ⟨q, List.mem_cons_of_mem p hq, ht⟩
      · rintro ⟨q, hq, ht⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [htp] at ht; injection ht with heq; exact Or.inl heq.symm
        · exact Or.inr ⟨q, hq', ht⟩
    | inG _ =>
      rw [extractH_mem f ps h]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, List.mem_cons_of_mem p hq, ht⟩,
             fun ⟨q, hq, ht⟩ => by rcases List.mem_cons.mp hq with rfl | hq'; rw [htp] at ht; cases ht; exact ⟨q, hq', ht⟩⟩
    | inW _ =>
      rw [extractH_mem f ps h]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, List.mem_cons_of_mem p hq, ht⟩,
             fun ⟨q, hq, ht⟩ => by rcases List.mem_cons.mp hq with rfl | hq'; rw [htp] at ht; cases ht; exact ⟨q, hq', ht⟩⟩

private theorem extract_lengths {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH)) :
    ∀ l : List (Fin k), (extractG f l).length + (extractW f l).length + (extractH f l).length = l.length
  | [] => by simp [extractG, extractW, extractH]
  | p :: ps => by
    have ih := extract_lengths f ps
    simp only [extractG, extractW, extractH, List.length_cons]
    cases tagOf (f p) <;> simp <;> omega

private theorem extractG_nodup {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH))
    (hfinj : ∀ p q, p ≠ q → f p ≠ f q) : ∀ l : List (Fin k), l.Nodup → (extractG f l).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, hnd => by
    rw [List.nodup_cons] at hnd; simp only [extractG]
    cases htp : tagOf (f p) with
    | inG u =>
      rw [List.nodup_cons]; refine ⟨?_, extractG_nodup f hfinj ps hnd.2⟩
      intro hm; rcases (extractG_mem f ps u).mp hm with ⟨q, hq, htq⟩
      exact hfinj p q (fun hEq => hnd.1 (hEq ▸ hq)) (tagOf_inj (htp.trans htq.symm))
    | inW _ => exact extractG_nodup f hfinj ps hnd.2
    | inH _ => exact extractG_nodup f hfinj ps hnd.2

private theorem extractW_nodup {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH))
    (hfinj : ∀ p q, p ≠ q → f p ≠ f q) : ∀ l : List (Fin k), l.Nodup → (extractW f l).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, hnd => by
    rw [List.nodup_cons] at hnd; simp only [extractW]
    cases htp : tagOf (f p) with
    | inW i =>
      rw [List.nodup_cons]; refine ⟨?_, extractW_nodup f hfinj ps hnd.2⟩
      intro hm; rcases (extractW_mem f ps i).mp hm with ⟨q, hq, htq⟩
      exact hfinj p q (fun hEq => hnd.1 (hEq ▸ hq)) (tagOf_inj (htp.trans htq.symm))
    | inG _ => exact extractW_nodup f hfinj ps hnd.2
    | inH _ => exact extractW_nodup f hfinj ps hnd.2

private theorem extractH_nodup {nG m nH k : Nat} (f : Fin k → Fin (nG + m + nH))
    (hfinj : ∀ p q, p ≠ q → f p ≠ f q) : ∀ l : List (Fin k), l.Nodup → (extractH f l).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, hnd => by
    rw [List.nodup_cons] at hnd; simp only [extractH]
    cases htp : tagOf (f p) with
    | inH h =>
      rw [List.nodup_cons]; refine ⟨?_, extractH_nodup f hfinj ps hnd.2⟩
      intro hm; rcases (extractH_mem f ps h).mp hm with ⟨q, hq, htq⟩
      exact hfinj p q (fun hEq => hnd.1 (hEq ▸ hq)) (tagOf_inj (htp.trans htq.symm))
    | inG _ => exact extractH_nodup f hfinj ps hnd.2
    | inW _ => exact extractH_nodup f hfinj ps hnd.2

theorem twinGlue_no_blue_clique (nG m nH s : Nat)
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (hEmb_inj : ∀ i j, embS i = embS j → i = j)
    (hG_noI : ¬ HasMonoClique nG s adjG false)
    (hH_noI3 : ¬ HasMonoClique nH 3 adjH false)
    (hBTF : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      adjG (embS i) (embS j) = false → adjG (embS i) (embS k) = false → adjG (embS j) (embS k) = false → False)
    (hCi : ∀ i : Fin m, ∀ h1 h2 : Fin nH, h1 ≠ h2 →
      edgeU i h1 = false → edgeW i h1 = false → edgeU i h2 = false → edgeW i h2 = false → adjH h1 h2 = true)
    (hBad : ∀ h : Fin nH, ∀ i j : Fin m, i ≠ j →
      edgeU i h = false → edgeW i h = false → edgeU j h = false → edgeW j h = false → adjG (embS i) (embS j) = true) :
    ¬ HasMonoClique (nG + m + nH) (s + 2) (twinGlue nG m nH adjG adjH embS edgeU edgeW) false := by
  rintro ⟨f, hfinj, hfadj⟩
  let all := List.finRange (s + 2)
  have hall_nd : all.Nodup := List.nodup_finRange (s + 2)
  let LG := extractG f all
  let LW := extractW f all
  let LH := extractH f all
  have hLG_nd : LG.Nodup := extractG_nodup f hfinj all hall_nd
  have hLW_nd : LW.Nodup := extractW_nodup f hfinj all hall_nd
  have hLH_nd : LH.Nodup := extractH_nodup f hfinj all hall_nd
  -- Split LW into doubled twins P (embS i ∈ LG) and single twins Q (embS i ∉ LG)
  let isDoubled : Fin m → Bool := fun i => LG.elem (embS i)
  let LP := LW.filter isDoubled
  let LQ := LW.filter (fun i => !isDoubled i)
  have hLP_nd : LP.Nodup := nodup_filter _ LW hLW_nd
  have hLQ_nd : LQ.Nodup := nodup_filter _ LW hLW_nd
  let UG : List (Fin nG) := LG ++ LQ.map embS
  have hUG_nd : UG.Nodup := by
    apply nodup_append LG _ hLG_nd (nodup_map_inj embS hEmb_inj _ hLQ_nd)
    intro u hu hm
    rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
    have hq : (!isDoubled i) = true := (List.mem_filter.mp hi).2
    simp only [isDoubled, Bool.not_eq_true'] at hq
    rw [List.elem_eq_true_of_mem hu] at hq; cases hq
  have hUG_blue : ∀ u ∈ UG, ∀ u' ∈ UG, u ≠ u' → adjG u u' = false := by
    intro u hu u' hu' hne
    rcases List.mem_append.mp hu with hu1 | hu2 <;> rcases List.mem_append.mp hu' with hu'1 | hu'2
    · rcases (extractG_mem f all u).mp hu1 with ⟨p, _, htp⟩
      rcases (extractG_mem f all u').mp hu'1 with ⟨q, _, htq⟩
      have hpq : p ≠ q := by intro hEq; subst hEq; rw [htp] at htq; injection htq with h; exact hne h
      have hadj := hfadj p q hpq; unfold twinGlue at hadj; rw [htp, htq] at hadj; exact hadj
    · rcases (extractG_mem f all u).mp hu1 with ⟨p, _, htp⟩
      rcases List.mem_map.mp hu'2 with ⟨j, hj, rfl⟩
      rcases (extractW_mem f all j).mp (List.mem_filter.mp hj).1 with ⟨q, _, htq⟩
      have hpq : p ≠ q := by intro hEq; subst hEq; rw [htp] at htq; cases htq
      have hadj := hfadj p q hpq; unfold twinGlue at hadj; rw [htp, htq] at hadj; exact hadj
    · rcases List.mem_map.mp hu2 with ⟨i, hi, rfl⟩
      rcases (extractW_mem f all i).mp (List.mem_filter.mp hi).1 with ⟨p, _, htp⟩
      rcases (extractG_mem f all u').mp hu'1 with ⟨q, _, htq⟩
      have hpq : p ≠ q := by intro hEq; subst hEq; rw [htp] at htq; cases htq
      have hadj := hfadj p q hpq; unfold twinGlue at hadj; rw [htp, htq] at hadj; exact hadj
    · rcases List.mem_map.mp hu2 with ⟨i, hi, rfl⟩
      rcases (extractW_mem f all i).mp (List.mem_filter.mp hi).1 with ⟨p, _, htp⟩
      rcases List.mem_map.mp hu'2 with ⟨j, hj, rfl⟩
      rcases (extractW_mem f all j).mp (List.mem_filter.mp hj).1 with ⟨q, _, htq⟩
      have hpq : p ≠ q := by
        intro hEq; subst hEq; rw [htp] at htq; injection htq with hij; exact hne (congrArg embS hij)
      have hadj := hfadj p q hpq; unfold twinGlue at hadj; rw [htp, htq] at hadj; exact hadj
  have hLH_blue : ∀ h1 ∈ LH, ∀ h2 ∈ LH, h1 ≠ h2 → adjH h1 h2 = false := by
    intro h1 hh1 h2 hh2 hne
    rcases (extractH_mem f all h1).mp hh1 with ⟨p, _, htp⟩
    rcases (extractH_mem f all h2).mp hh2 with ⟨q, _, htq⟩
    have hpq : p ≠ q := by intro hEq; subst hEq; rw [htp] at htq; injection htq with h; exact hne h
    have hadj := hfadj p q hpq; unfold twinGlue at hadj; rw [htp, htq] at hadj; exact hadj
  have hUG_lt : UG.length < s := blue_list_lt adjG hG_noI UG hUG_nd hUG_blue
  have hLH_lt : LH.length < 3 := blue_list_lt adjH hH_noI3 LH hLH_nd hLH_blue
  -- Every i ∈ LP has both u_i = embS i in LG and w_i in LW, so misses every h ∈ LH via both edgeU and edgeW!
  have hLP_miss : ∀ i ∈ LP, ∀ h ∈ LH, edgeU i h = false ∧ edgeW i h = false := by
    intro i hi h hh
    have hiW : i ∈ LW := (List.mem_filter.mp hi).1
    have hiG : embS i ∈ LG := List.mem_of_elem_eq_true (List.mem_filter.mp hi).2
    rcases (extractG_mem f all (embS i)).mp hiG with ⟨pG, _, htpG⟩
    rcases (extractW_mem f all i).mp hiW with ⟨pW, _, htpW⟩
    rcases (extractH_mem f all h).mp hh with ⟨pH, _, htpH⟩
    have hpGH : pG ≠ pH := by intro hEq; subst hEq; rw [htpG] at htpH; cases htpH
    have hpWH : pW ≠ pH := by intro hEq; subst hEq; rw [htpW] at htpH; cases htpH
    have h1 := hfadj pG pH hpGH; unfold twinGlue at h1; rw [htpG, htpH] at h1
    simp only [twinAdjTag, findEmb_of_eq embS hEmb_inj i] at h1
    have h2 := hfadj pW pH hpWH; unfold twinGlue at h2; rw [htpW, htpH] at h2
    exact ⟨h1, h2⟩
  have hLP_blue : ∀ i ∈ LP, ∀ j ∈ LP, i ≠ j → adjG (embS i) (embS j) = false := by
    intro i hi j hj hij
    rcases (extractW_mem f all i).mp (List.mem_filter.mp hi).1 with ⟨p, _, htp⟩
    rcases (extractW_mem f all j).mp (List.mem_filter.mp hj).1 with ⟨q, _, htq⟩
    have hpq : p ≠ q := by intro hEq; subst hEq; rw [htp] at htq; injection htq with h; exact hij h
    have hadj := hfadj p q hpq; unfold twinGlue at hadj; rw [htp, htq] at hadj; exact hadj
  -- Key bound: LP.length + LH.length ≤ 2!
  have hsum_le2 : LP.length + LH.length ≤ 2 := by
    match hLH_eq : LH with
    | [] =>
      -- Need LP.length ≤ 2 (since S is blue-triangle-free!)
      by_cases hle : LP.length ≤ 2
      · simp [hle]
      · exfalso
        have h3 : 2 < LP.length := by omega
        let i0 := LP.get ⟨0, by omega⟩
        let i1 := LP.get ⟨1, by omega⟩
        let i2 := LP.get ⟨2, by omega⟩
        have h01 : i0 ≠ i1 := fun heq => by have := Fin.mk.inj (nodup_get_inj LP hLP_nd ⟨0, by omega⟩ ⟨1, by omega⟩ heq); omega
        have h02 : i0 ≠ i2 := fun heq => by have := Fin.mk.inj (nodup_get_inj LP hLP_nd ⟨0, by omega⟩ ⟨2, by omega⟩ heq); omega
        have h12 : i1 ≠ i2 := fun heq => by have := Fin.mk.inj (nodup_get_inj LP hLP_nd ⟨1, by omega⟩ ⟨2, by omega⟩ heq); omega
        exact hBTF i0 i1 i2 h01 h02 h12
          (hLP_blue i0 (List.get_mem LP _) i1 (List.get_mem LP _) h01)
          (hLP_blue i0 (List.get_mem LP _) i2 (List.get_mem LP _) h02)
          (hLP_blue i1 (List.get_mem LP _) i2 (List.get_mem LP _) h12)
    | [h1] =>
      -- Need LP.length ≤ 1 (since Bad(h1) is a red clique in S!)
      by_cases hle : LP.length ≤ 1
      · simp; omega
      · exfalso
        let i0 := LP.get ⟨0, by omega⟩
        let i1 := LP.get ⟨1, by omega⟩
        have h01 : i0 ≠ i1 := fun heq => by have := Fin.mk.inj (nodup_get_inj LP hLP_nd ⟨0, by omega⟩ ⟨1, by omega⟩ heq); omega
        have hm0 := hLP_miss i0 (List.get_mem LP _) h1 List.mem_cons_self
        have hm1 := hLP_miss i1 (List.get_mem LP _) h1 List.mem_cons_self
        have hred := hBad h1 i0 i1 h01 hm0.1 hm0.2 hm1.1 hm1.2
        have hbl := hLP_blue i0 (List.get_mem LP _) i1 (List.get_mem LP _) h01
        rw [hred] at hbl; cases hbl
    | [h1, h2] =>
      -- Need LP.length = 0 (since C_i is a red clique in H!)
      by_cases h0 : LP.length = 0
      · simp [h0]
      · exfalso
        let i0 := LP.get ⟨0, by omega⟩
        have h12 : h1 ≠ h2 := by
          rw [List.nodup_cons] at hLH_nd
          intro heq; subst heq; exact hLH_nd.1 List.mem_cons_self
        have hm1 := hLP_miss i0 (List.get_mem LP _) h1 List.mem_cons_self
        have hm2 := hLP_miss i0 (List.get_mem LP _) h2 (List.mem_cons_of_mem h1 List.mem_cons_self)
        have hred := hCi i0 h1 h2 h12 hm1.1 hm1.2 hm2.1 hm2.2
        have hbl := hLH_blue h1 List.mem_cons_self h2 (List.mem_cons_of_mem h1 List.mem_cons_self) h12
        rw [hred] at hbl; cases hbl
    | _ :: _ :: _ :: _ =>
      simp at hLH_lt; omega
  have hpart : LG.length + LW.length + LH.length = s + 2 := by
    have h1 : LG.length + LW.length + LH.length = all.length := extract_lengths f all
    have h2 : all.length = s + 2 := List.length_finRange
    omega
  have hLW_split : LP.length + LQ.length = LW.length := length_filter_partition isDoubled LW
  have hUG_len : UG.length = LG.length + LQ.length := by simp [UG]
  omega

/-- Combined Pure-Kernel Twin-Partition Gluing Theorem. -/
theorem twin_gluing_theorem (nG m nH r s : Nat)
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (hr : r ≥ 1)
    (hG_sym : IsSymmIrr nG adjG)
    (hH_sym : IsSymmIrr nH adjH)
    (hEmb_inj : ∀ i j, embS i = embS j → i = j)
    (hG_noK : ¬ HasMonoClique nG r adjG true)
    (hG_noI : ¬ HasMonoClique nG s adjG false)
    (hH_noI3 : ¬ HasMonoClique nH 3 adjH false)
    (hCore_noK : ¬ HasMonoClique (m + m + nH) r (twinCore nG m nH adjG adjH embS edgeU edgeW) true)
    (hBTF : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      adjG (embS i) (embS j) = false → adjG (embS i) (embS k) = false → adjG (embS j) (embS k) = false → False)
    (hCi : ∀ i : Fin m, ∀ h1 h2 : Fin nH, h1 ≠ h2 →
      edgeU i h1 = false → edgeW i h1 = false → edgeU i h2 = false → edgeW i h2 = false → adjH h1 h2 = true)
    (hBad : ∀ h : Fin nH, ∀ i j : Fin m, i ≠ j →
      edgeU i h = false → edgeW i h = false → edgeU j h = false → edgeW j h = false → adjG (embS i) (embS j) = true) :
    IsSymmIrr (nG + m + nH) (twinGlue nG m nH adjG adjH embS edgeU edgeW) ∧
    ¬ HasMonoClique (nG + m + nH) r (twinGlue nG m nH adjG adjH embS edgeU edgeW) true ∧
    ¬ HasMonoClique (nG + m + nH) (s + 2) (twinGlue nG m nH adjG adjH embS edgeU edgeW) false :=
  ⟨twinGlue_isSymmIrr nG m nH adjG adjH embS edgeU edgeW hG_sym hH_sym,
   twinGlue_no_red_clique nG m nH r adjG adjH embS edgeU edgeW hr hG_sym hEmb_inj hG_noK hCore_noK,
   twinGlue_no_blue_clique nG m nH s adjG adjH embS edgeU edgeW hEmb_inj hG_noI hH_noI3 hBTF hCi hBad⟩

/-! ### Finite Decidable Side-Condition Checkers (`by rfl`) -/

def checkBTF {nG m : Nat} (adjG : Fin nG → Fin nG → Bool) (embS : Fin m → Fin nG) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if i == j || adjG (embS i) (embS j) then true
      else (List.finRange m).all fun k =>
        if k == i || k == j then true
        else adjG (embS i) (embS k) || adjG (embS j) (embS k)

theorem checkBTF_sound {nG m : Nat} (adjG : Fin nG → Fin nG → Bool) (embS : Fin m → Fin nG)
    (h : checkBTF adjG embS = true) :
    ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      adjG (embS i) (embS j) = false → adjG (embS i) (embS k) = false → adjG (embS j) (embS k) = false → False := by
  intro i j k hij hik hjk eij eik ejk
  unfold checkBTF at h
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  simp only [beq_false_of_ne hij, eij, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hj
  have hk := List.all_eq_true.mp hj k (List.mem_finRange k)
  simp only [beq_false_of_ne hik.symm, beq_false_of_ne hjk.symm, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             eik, ejk, Bool.false_eq_true] at hk

def checkCi {m nH : Nat} (adjH : Fin nH → Fin nH → Bool) (edgeU edgeW : Fin m → Fin nH → Bool) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange nH).all fun h1 =>
      if edgeU i h1 || edgeW i h1 then true
      else (List.finRange nH).all fun h2 =>
        if h1 == h2 || edgeU i h2 || edgeW i h2 then true
        else adjH h1 h2

theorem checkCi_sound {m nH : Nat} (adjH : Fin nH → Fin nH → Bool) (edgeU edgeW : Fin m → Fin nH → Bool)
    (h : checkCi adjH edgeU edgeW = true) :
    ∀ i : Fin m, ∀ h1 h2 : Fin nH, h1 ≠ h2 →
      edgeU i h1 = false → edgeW i h1 = false → edgeU i h2 = false → edgeW i h2 = false → adjH h1 h2 = true := by
  intro i h1 h2 hne u1 w1 u2 w2
  unfold checkCi at h
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hh1 := List.all_eq_true.mp hi h1 (List.mem_finRange h1)
  simp only [u1, w1, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hh1
  have hh2 := List.all_eq_true.mp hh1 h2 (List.mem_finRange h2)
  simp only [beq_false_of_ne hne, u2, w2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hh2
  exact hh2

def checkBad {nG m nH : Nat} (adjG : Fin nG → Fin nG → Bool)
    (embS : Fin m → Fin nG) (edgeU edgeW : Fin m → Fin nH → Bool) : Bool :=
  (List.finRange nH).all fun h =>
    (List.finRange m).all fun i =>
      if edgeU i h || edgeW i h then true
      else (List.finRange m).all fun j =>
        if i == j || edgeU j h || edgeW j h then true
        else adjG (embS i) (embS j)

theorem checkBad_sound {nG m nH : Nat} (adjG : Fin nG → Fin nG → Bool)
    (embS : Fin m → Fin nG) (edgeU edgeW : Fin m → Fin nH → Bool)
    (h : checkBad adjG embS edgeU edgeW = true) :
    ∀ h0 : Fin nH, ∀ i j : Fin m, i ≠ j →
      edgeU i h0 = false → edgeW i h0 = false → edgeU j h0 = false → edgeW j h0 = false → adjG (embS i) (embS j) = true := by
  intro h0 i j hne ui wi uj wj
  unfold checkBad at h
  have hh := List.all_eq_true.mp h h0 (List.mem_finRange h0)
  have hi := List.all_eq_true.mp hh i (List.mem_finRange i)
  simp only [ui, wi, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hi
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  simp only [beq_false_of_ne hne, uj, wj, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hj
  exact hj

def checkCoreRow {nG m nH : Nat}
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (rowCore : Nat → Nat) : Bool :=
  (List.finRange (m + m + nH)).all fun x =>
    (List.finRange (m + m + nH)).all fun y =>
      twinCore nG m nH adjG adjH embS edgeU edgeW x y == (rowCore x.val).testBit y.val

theorem noRedCore_of_mask {nG m nH r : Nat}
    (adjG : Fin nG → Fin nG → Bool)
    (adjH : Fin nH → Fin nH → Bool)
    (embS : Fin m → Fin nG)
    (edgeU edgeW : Fin m → Fin nH → Bool)
    (rowCore : Nat → Nat)
    (hEq : checkCoreRow adjG adjH embS edgeU edgeW rowCore = true)
    (hNo : NoCliqueMask rowCore r ((1 <<< (m + m + nH)) - 1)) :
    ¬ HasMonoClique (m + m + nH) r (twinCore nG m nH adjG adjH embS edgeU edgeW) true := by
  rintro ⟨f, hfinj, hfadj⟩
  apply hNo (fun i => (f i).val)
  · intro i
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    simp [(f i).isLt]
  · intro i j hij heq; exact hfinj i j hij (Fin.ext heq)
  · intro i j hij
    unfold checkCoreRow at hEq
    have hx := List.all_eq_true.mp hEq (f i) (List.mem_finRange (f i))
    have hy := List.all_eq_true.mp hx (f j) (List.mem_finRange (f j))
    rw [← eq_of_beq hy]
    exact hfadj i j hij

end LeapsInBounds.Proofs.RamseyTwin

