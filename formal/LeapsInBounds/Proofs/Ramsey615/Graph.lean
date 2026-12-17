import LeapsInBounds.Proofs.Ramsey615.Core

/-!
# Ramsey615.Graph — Algebraic Definition, Automorphism Group, and Edge-Orbit Rank for `R(6, 15) >= 413`

Base 402-vertex graph: metacyclic Frobenius Cayley graph on `Z_67 ⋊_38 Z_6` (`|Aut| = 8,844`),
extended by 10 maximal block-support apex vertices (`402..411`) to yield the 412-vertex
`(6, 15)`-Ramsey graph `adj412`. Includes:
- `adj402`, `adj412`, `adj412_symm_irr`
- Order-8,844 automorphism group (`powT`, `powR`, `powH`) preserving `edgeOid`
- Involution `sigma02 = powT 2 ∘ powH 11` swapping `0 ↔ 2`
- Undirected blue edge-orbit rank `uorbRank : Nat → Nat → Nat` (`0..9`)
-/

set_option maxRecDepth 200000

namespace LeapsInBounds.Proofs.Ramsey615

/-- Cubic coset index in `Z_67^*` (base primitive root `2`, mod `3`, packed 2 bits per residue); `0 ↦ 0`. -/
def coset67 (x : Nat) : Nat :=
  (0x486069055a10866aa99204a5506909210 >>> (2 * x)) &&& 3

/-- Power `e < 22` of `8 = 2^3 (mod 67)` mapping `x ∈ Z_67^*` to its coset representative in `{1, 2, 4}`. -/
def opow67 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 9 | 4 => 0 | 5 => 17 | 6 => 9 | 7 => 15 | 8 => 21 | 9 => 18
  | 10 => 17 | 11 => 3 | 12 => 9 | 13 => 16 | 14 => 14 | 15 => 4 | 16 => 21 | 17 => 1 | 18 => 18 | 19 => 19
  | 20 => 17 | 21 => 2 | 22 => 2 | 23 => 13 | 24 => 8 | 25 => 12 | 26 => 16 | 27 => 5 | 28 => 14 | 29 => 8
  | 30 => 4 | 31 => 7 | 32 => 21 | 33 => 12 | 34 => 1 | 35 => 10 | 36 => 18 | 37 => 15 | 38 => 19 | 39 => 3
  | 40 => 16 | 41 => 5 | 42 => 1 | 43 => 19 | 44 => 2 | 45 => 13 | 46 => 13 | 47 => 6 | 48 => 8 | 49 => 7
  | 50 => 12 | 51 => 10 | 52 => 15 | 53 => 3 | 54 => 5 | 55 => 20 | 56 => 14 | 57 => 6 | 58 => 7 | 59 => 10
  | 60 => 4 | 61 => 20 | 62 => 6 | 63 => 11 | 64 => 20 | 65 => 11 | 66 => 11
  | _ => 0

/-- Balanced 1-coset-per-block Red edge indicator for `Z_67 ⋊_38 Z_6` (`dc = 3` denotes `y = x`). -/
def inS (da dc : Nat) : Bool :=
  match da, dc with
  | 0, 0 => true
  | 1, 0 => true
  | 1, 3 => true
  | 2, 2 => true
  | 3, 2 => true
  | 4, 1 => true
  | 5, 1 => true
  | 5, 3 => true
  | _, _ => false

/-- Directed edge-orbit ID `da * 4 + dc ∈ 0..23` for `u = 67*a + x`, `v = 67*b + y`. -/
def edgeOid (u v : Nat) : Nat :=
  let a := u / 67
  let x := u % 67
  let b := v / 67
  let y := v % 67
  let da := (b + 6 - a) % 6
  let dc := if y == x then 3 else (coset67 ((y + 67 - x) % 67) + a) % 3
  da * 4 + dc

/-- Base 402-vertex adjacency (`u = 67*a + x`, `v = 67*b + y`). -/
def adj402 (u v : Nat) : Bool :=
  if u == v then false
  else
    let a := u / 67
    let x := u % 67
    let b := v / 67
    let y := v % 67
    let da := (b + 6 - a) % 6
    let dc := if y == x then 3 else (coset67 ((y + 67 - x) % 67) + a) % 3
    inS da dc

/-- 6-bit red block-supports of the 10 apex vertices (`402..411`). -/
def apexSupp (i : Nat) : Nat :=
  match i with
  | 0 => 3   | 1 => 6   | 2 => 12  | 3 => 24  | 4 => 33
  | 5 => 48  | 6 => 21  | 7 => 42  | 8 => 21  | 9 => 42
  | _ => 0

/-- 10x10 red adjacency bitmasks among the 10 apex vertices (`402..411`). -/
def apexRow (i : Nat) : Nat :=
  match i with
  | 0 => 0    | 1 => 960  | 2 => 1008 | 3 => 976  | 4 => 972
  | 5 => 964  | 6 => 702  | 7 => 382  | 8 => 702  | 9 => 382
  | _ => 0

def apexEdge (i j : Nat) : Bool := (apexRow i).testBit j

/-- Complete 412-vertex `(6, 15)`-Ramsey graph proving `R(6, 15) >= 413`. -/
def adj412 (u v : Fin 412) : Bool :=
  if u.val < 402 then
    if v.val < 402 then adj402 u.val v.val
    else (apexSupp (v.val - 402)).testBit (u.val / 67)
  else
    if v.val < 402 then (apexSupp (u.val - 402)).testBit (v.val / 67)
    else apexEdge (u.val - 402) (v.val - 402)

/-! ### Core Finite-Field Lemmas on `Z_67` -/

theorem coset67_lt3 : ∀ d : Fin 67, coset67 d.val < 3 := by decide

theorem coset67_neg : ∀ d : Fin 67, coset67 ((67 - d.val) % 67) = coset67 d.val := by decide

private theorem inS_symm_aux : ∀ a b : Fin 6, ∀ c : Fin 3,
    inS ((b.val + 6 - a.val) % 6) ((c.val + a.val) % 3) =
    inS ((a.val + 6 - b.val) % 6) ((c.val + b.val) % 3) := by
  decide

private theorem inS_symm_zero : ∀ a b : Fin 6,
    inS ((b.val + 6 - a.val) % 6) 3 = inS ((a.val + 6 - b.val) % 6) 3 := by
  decide

private theorem apexEdge_symm_irr :
    (∀ i : Fin 10, apexEdge i.val i.val = false) ∧
    (∀ i j : Fin 10, apexEdge i.val j.val = apexEdge j.val i.val) := by
  decide

theorem adj402_irr (u : Nat) : adj402 u u = false := by
  unfold adj402; simp only [beq_self_eq_true, ite_true]

theorem adj402_symm (u v : Nat) (hu : u < 402) (hv : v < 402) : adj402 u v = adj402 v u := by
  if huv : u = v then
    subst huv; rfl
  else
    unfold adj402
    have hvu : v ≠ u := Ne.symm huv
    simp only [beq_iff_eq, huv, hvu, ite_false]
    have ha : u / 67 < 6 := by omega
    have hb : v / 67 < 6 := by omega
    if hxy : v % 67 = u % 67 then
      simp only [hxy, ite_true]
      exact inS_symm_zero ⟨u / 67, ha⟩ ⟨v / 67, hb⟩
    else
      have hyx : u % 67 ≠ v % 67 := Ne.symm hxy
      simp only [hxy, hyx, ite_false]
      let d := (v % 67 + 67 - u % 67) % 67
      have hd : d < 67 := Nat.mod_lt _ (by omega)
      have hneg : (u % 67 + 67 - v % 67) % 67 = (67 - d) % 67 := by omega
      rw [hneg, coset67_neg ⟨d, hd⟩]
      exact inS_symm_aux ⟨u / 67, ha⟩ ⟨v / 67, hb⟩ ⟨coset67 d, coset67_lt3 ⟨d, hd⟩⟩

theorem adj412_symm_irr :
    (∀ u : Fin 412, adj412 u u = false) ∧ (∀ u v : Fin 412, adj412 u v = adj412 v u) := by
  refine ⟨?_, ?_⟩
  · intro u
    unfold adj412
    split
    · exact adj402_irr u.val
    · next hge => exact apexEdge_symm_irr.1 ⟨u.val - 402, by omega⟩
  · intro u v
    unfold adj412
    split <;> split
    · exact adj402_symm u.val v.val (by assumption) (by assumption)
    · rfl
    · rfl
    · exact apexEdge_symm_irr.2 ⟨u.val - 402, by omega⟩ ⟨v.val - 402, by omega⟩

/-! ### Exact Order-8,844 Automorphism Group of `adj402` (`Z_67 ⋊_38 Z_6` + `H = (Z_67^*)^3`) -/

def powT (t u : Nat) : Nat := (u / 67) * 67 + (u % 67 + t) % 67

def mulR (r : Nat) : Nat :=
  match r % 6 with | 0 => 1 | 1 => 38 | 2 => 37 | 3 => 66 | 4 => 29 | _ => 30

def powR (r u : Nat) : Nat := ((u / 67 + r) % 6) * 67 + (mulR r * (u % 67)) % 67

def pow8Mod67 : Nat → Nat
  | 0 => 1
  | k + 1 => (8 * pow8Mod67 k) % 67

def mulH (h : Nat) : Nat := pow8Mod67 (h % 22)

def powH (h u : Nat) : Nat := (u / 67) * 67 + (mulH h * (u % 67)) % 67

private theorem mul_sub_mod67 (m x y : Nat) (hx : x < 67) (hy : y < 67) :
    ((m * y) % 67 + 67 - (m * x) % 67) % 67 = (m * ((y + 67 - x) % 67)) % 67 := by
  have heq : (m * ((y + 67 - x) % 67) + m * x) % 67 = (m * y) % 67 := by
    rw [← Nat.mul_add]
    have hsum : ((y + 67 - x) % 67 + x) % 67 = y % 67 := by omega
    rw [Nat.mul_mod, hsum, ← Nat.mul_mod]
  have h2 := Nat.mod_lt (m * x) (by omega : 0 < 67)
  have h3 := Nat.mod_lt (m * y) (by omega : 0 < 67)
  have h4 := Nat.mod_lt (m * ((y + 67 - x) % 67)) (by omega : 0 < 67)
  have hadd : (m * ((y + 67 - x) % 67) % 67 + (m * x) % 67) % 67 = (m * y) % 67 := by
    rw [← Nat.add_mod, heq]
  omega

theorem powT_lt (t u : Nat) (hu : u < 402) : powT t u < 402 := by
  unfold powT; have := Nat.mod_lt (u % 67 + t) (by omega : 0 < 67); omega

theorem powT_block (t u : Nat) : powT t u / 67 = u / 67 := by
  unfold powT; have := Nat.mod_lt (u % 67 + t) (by omega : 0 < 67); omega

theorem powT_inj (t u v : Nat) (h : powT t u = powT t v) : u = v := by
  unfold powT at h
  have h1 := Nat.mod_lt (u % 67 + t) (by omega : 0 < 67)
  have h2 := Nat.mod_lt (v % 67 + t) (by omega : 0 < 67)
  have hb : u / 67 = v / 67 := by omega
  have hx : (u % 67 + t) % 67 = (v % 67 + t) % 67 := by omega
  have hxm : u % 67 = v % 67 := by omega
  omega

theorem powT_edgeOid (t u v : Nat) : edgeOid (powT t u) (powT t v) = edgeOid u v := by
  unfold edgeOid
  have hbu := powT_block t u
  have hbv := powT_block t v
  have hmu : powT t u % 67 = (u % 67 + t) % 67 := by
    unfold powT; have := Nat.mod_lt (u % 67 + t) (by omega : 0 < 67); omega
  have hmv : powT t v % 67 = (v % 67 + t) % 67 := by
    unfold powT; have := Nat.mod_lt (v % 67 + t) (by omega : 0 < 67); omega
  dsimp only
  rw [hbu, hbv, hmu, hmv]
  have hdiff : ((v % 67 + t) % 67 + 67 - (u % 67 + t) % 67) % 67 = (v % 67 + 67 - u % 67) % 67 := by omega
  rw [hdiff]
  if hxy : v % 67 = u % 67 then
    simp only [hxy, beq_self_eq_true, ite_true]
  else
    have h2 : (v % 67 + t) % 67 ≠ (u % 67 + t) % 67 := by omega
    simp only [beq_iff_eq, hxy, h2, ite_false]

theorem powT_aut (t u v : Nat) : adj402 (powT t u) (powT t v) = adj402 u v := by
  unfold adj402
  if huv : u = v then
    subst huv; simp
  else
    have hpne : powT t u ≠ powT t v := fun heq => huv (powT_inj t u v heq)
    simp only [beq_iff_eq, huv, hpne, ite_false]
    have hbu := powT_block t u
    have hbv := powT_block t v
    have hmu : powT t u % 67 = (u % 67 + t) % 67 := by
      unfold powT; have := Nat.mod_lt (u % 67 + t) (by omega : 0 < 67); omega
    have hmv : powT t v % 67 = (v % 67 + t) % 67 := by
      unfold powT; have := Nat.mod_lt (v % 67 + t) (by omega : 0 < 67); omega
    rw [hbu, hbv, hmu, hmv]
    have hdiff : ((v % 67 + t) % 67 + 67 - (u % 67 + t) % 67) % 67 = (v % 67 + 67 - u % 67) % 67 := by omega
    rw [hdiff]
    if hxy : v % 67 = u % 67 then
      simp only [hxy, ite_true]
    else
      have h2 : (v % 67 + t) % 67 ≠ (u % 67 + t) % 67 := by omega
      simp only [hxy, h2, ite_false]

private theorem mulR_nz : ∀ r : Fin 6, ∀ d : Fin 67, d.val ≠ 0 →
    (mulR r.val * d.val) % 67 ≠ 0 ∧
    coset67 ((mulR r.val * d.val) % 67) = (coset67 d.val + (6 - r.val) % 3) % 3 := by
  decide

private theorem mulR_mod6 (r : Nat) : mulR r = mulR (r % 6) := by
  unfold mulR; simp

theorem powR_lt (r u : Nat) : powR r u < 402 := by
  unfold powR
  have h1 := Nat.mod_lt (u / 67 + r) (by omega : 0 < 6)
  have h2 := Nat.mod_lt (mulR r * (u % 67)) (by omega : 0 < 67)
  omega

theorem powR_block (r u : Nat) : powR r u / 67 = (u / 67 + r) % 6 := by
  unfold powR
  have h2 := Nat.mod_lt (mulR r * (u % 67)) (by omega : 0 < 67)
  omega

theorem powR_inj (r u v : Nat) (hu : u < 402) (hv : v < 402) (h : powR r u = powR r v) : u = v := by
  have hb : (u / 67 + r) % 6 = (v / 67 + r) % 6 := by rw [← powR_block r u, ← powR_block r v, h]
  have hbu : u / 67 = v / 67 := by omega
  have hmod : (mulR r * (u % 67)) % 67 = (mulR r * (v % 67)) % 67 := by
    unfold powR at h
    have h1 := Nat.mod_lt (mulR r * (u % 67)) (by omega : 0 < 67)
    have h2 := Nat.mod_lt (mulR r * (v % 67)) (by omega : 0 < 67)
    omega
  if hxy : v % 67 = u % 67 then
    omega
  else
    exfalso
    let d := (v % 67 + 67 - u % 67) % 67
    have hd : d < 67 := Nat.mod_lt _ (by omega)
    have hdnz : d ≠ 0 := by omega
    have hsub := mul_sub_mod67 (mulR r) (u % 67) (v % 67) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
    rw [hmod] at hsub
    have hzero : (mulR r * d) % 67 = 0 := by
      have hlhs : ((mulR r * (v % 67)) % 67 + 67 - (mulR r * (v % 67)) % 67) % 67 = 0 := by omega
      rw [hlhs] at hsub; exact hsub.symm
    rw [mulR_mod6 r] at hzero
    exact (mulR_nz ⟨r % 6, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).1 hzero

theorem powR_edgeOid (r u v : Nat) (hu : u < 402) (hv : v < 402) :
    edgeOid (powR r u) (powR r v) = edgeOid u v := by
  unfold edgeOid
  have hbu := powR_block r u
  have hbv := powR_block r v
  have hmu : powR r u % 67 = (mulR r * (u % 67)) % 67 := by
    unfold powR; have := Nat.mod_lt (mulR r * (u % 67)) (by omega : 0 < 67); omega
  have hmv : powR r v % 67 = (mulR r * (v % 67)) % 67 := by
    unfold powR; have := Nat.mod_lt (mulR r * (v % 67)) (by omega : 0 < 67); omega
  dsimp only
  rw [hbu, hbv, hmu, hmv]
  have hda : ((v / 67 + r) % 6 + 6 - (u / 67 + r) % 6) % 6 = (v / 67 + 6 - u / 67) % 6 := by omega
  rw [hda]
  if hxy : v % 67 = u % 67 then
    simp [hxy]
  else
    let d := (v % 67 + 67 - u % 67) % 67
    have hd : d < 67 := Nat.mod_lt _ (by omega)
    have hdnz : d ≠ 0 := by omega
    have hsub := mul_sub_mod67 (mulR r) (u % 67) (v % 67) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
    have h2 : (mulR r * (v % 67)) % 67 ≠ (mulR r * (u % 67)) % 67 := by
      intro heq
      rw [heq] at hsub
      have hlhs : ((mulR r * (u % 67)) % 67 + 67 - (mulR r * (u % 67)) % 67) % 67 = 0 := by omega
      rw [hlhs] at hsub
      have hz : (mulR (r % 6) * d) % 67 = 0 := by rw [← mulR_mod6 r]; exact hsub.symm
      exact (mulR_nz ⟨r % 6, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
    simp only [beq_iff_eq, hxy, h2, ite_false]
    rw [hsub, mulR_mod6 r]
    have hcos := (mulR_nz ⟨r % 6, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).2
    rw [hcos]
    have hsh : ((coset67 d + (6 - r % 6) % 3) % 3 + (u / 67 + r) % 6) % 3 =
               (coset67 d + u / 67) % 3 := by omega
    rw [hsh]

theorem powR_aut (r u v : Nat) (hu : u < 402) (hv : v < 402) :
    adj402 (powR r u) (powR r v) = adj402 u v := by
  unfold adj402
  if huv : u = v then
    subst huv; simp
  else
    have hpne : powR r u ≠ powR r v := fun heq => huv (powR_inj r u v hu hv heq)
    simp only [beq_iff_eq, huv, hpne, ite_false]
    have hbu := powR_block r u
    have hbv := powR_block r v
    have hmu : powR r u % 67 = (mulR r * (u % 67)) % 67 := by
      unfold powR; have := Nat.mod_lt (mulR r * (u % 67)) (by omega : 0 < 67); omega
    have hmv : powR r v % 67 = (mulR r * (v % 67)) % 67 := by
      unfold powR; have := Nat.mod_lt (mulR r * (v % 67)) (by omega : 0 < 67); omega
    rw [hbu, hbv, hmu, hmv]
    have hda : ((v / 67 + r) % 6 + 6 - (u / 67 + r) % 6) % 6 = (v / 67 + 6 - u / 67) % 6 := by omega
    rw [hda]
    if hxy : v % 67 = u % 67 then
      simp only [hxy, ite_true]
    else
      let d := (v % 67 + 67 - u % 67) % 67
      have hd : d < 67 := Nat.mod_lt _ (by omega)
      have hdnz : d ≠ 0 := by omega
      have hsub := mul_sub_mod67 (mulR r) (u % 67) (v % 67) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
      have h2 : (mulR r * (v % 67)) % 67 ≠ (mulR r * (u % 67)) % 67 := by
        intro heq
        rw [heq] at hsub
        have hlhs : ((mulR r * (u % 67)) % 67 + 67 - (mulR r * (u % 67)) % 67) % 67 = 0 := by omega
        rw [hlhs] at hsub
        have hz : (mulR (r % 6) * d) % 67 = 0 := by rw [← mulR_mod6 r]; exact hsub.symm
        exact (mulR_nz ⟨r % 6, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
      simp only [hxy, h2, ite_false]
      rw [hsub, mulR_mod6 r]
      have hcos := (mulR_nz ⟨r % 6, Nat.mod_lt r (by omega)⟩ ⟨d, hd⟩ hdnz).2
      rw [hcos]
      have hsh : ((coset67 d + (6 - r % 6) % 3) % 3 + (u / 67 + r) % 6) % 3 =
                 (coset67 d + u / 67) % 3 := by omega
      rw [hsh]

private theorem mulH_nz : ∀ h : Fin 22, ∀ d : Fin 67, d.val ≠ 0 →
    (mulH h.val * d.val) % 67 ≠ 0 ∧
    coset67 ((mulH h.val * d.val) % 67) = coset67 d.val := by
  decide

private theorem mulH_mod22 (h : Nat) : mulH h = mulH (h % 22) := by
  unfold mulH; simp

theorem powH_lt (h u : Nat) (hu : u < 402) : powH h u < 402 := by
  unfold powH; have := Nat.mod_lt (mulH h * (u % 67)) (by omega : 0 < 67); omega

theorem powH_block (h u : Nat) : powH h u / 67 = u / 67 := by
  unfold powH; have := Nat.mod_lt (mulH h * (u % 67)) (by omega : 0 < 67); omega

theorem powH_zero_fix (h a : Nat) : powH h (a * 67) = a * 67 := by
  unfold powH; simp

theorem powH_inj (h u v : Nat) (heq : powH h u = powH h v) : u = v := by
  have hb : u / 67 = v / 67 := by rw [← powH_block h u, ← powH_block h v, heq]
  have hmod : (mulH h * (u % 67)) % 67 = (mulH h * (v % 67)) % 67 := by
    unfold powH at heq
    have h1 := Nat.mod_lt (mulH h * (u % 67)) (by omega : 0 < 67)
    have h2 := Nat.mod_lt (mulH h * (v % 67)) (by omega : 0 < 67)
    omega
  if hxy : v % 67 = u % 67 then
    omega
  else
    exfalso
    let d := (v % 67 + 67 - u % 67) % 67
    have hd : d < 67 := Nat.mod_lt _ (by omega)
    have hdnz : d ≠ 0 := by omega
    have hsub := mul_sub_mod67 (mulH h) (u % 67) (v % 67) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
    rw [hmod] at hsub
    have hlhs : ((mulH h * (v % 67)) % 67 + 67 - (mulH h * (v % 67)) % 67) % 67 = 0 := by omega
    rw [hlhs] at hsub
    have hzero : (mulH (h % 22) * d) % 67 = 0 := by rw [← mulH_mod22 h]; exact hsub.symm
    exact (mulH_nz ⟨h % 22, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).1 hzero

theorem powH_edgeOid (h u v : Nat) : edgeOid (powH h u) (powH h v) = edgeOid u v := by
  unfold edgeOid
  have hbu := powH_block h u
  have hbv := powH_block h v
  have hmu : powH h u % 67 = (mulH h * (u % 67)) % 67 := by
    unfold powH; have := Nat.mod_lt (mulH h * (u % 67)) (by omega : 0 < 67); omega
  have hmv : powH h v % 67 = (mulH h * (v % 67)) % 67 := by
    unfold powH; have := Nat.mod_lt (mulH h * (v % 67)) (by omega : 0 < 67); omega
  dsimp only
  rw [hbu, hbv, hmu, hmv]
  if hxy : v % 67 = u % 67 then
    simp [hxy]
  else
    let d := (v % 67 + 67 - u % 67) % 67
    have hd : d < 67 := Nat.mod_lt _ (by omega)
    have hdnz : d ≠ 0 := by omega
    have hsub := mul_sub_mod67 (mulH h) (u % 67) (v % 67) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
    have h2 : (mulH h * (v % 67)) % 67 ≠ (mulH h * (u % 67)) % 67 := by
      intro heq
      rw [heq] at hsub
      have hlhs : ((mulH h * (u % 67)) % 67 + 67 - (mulH h * (u % 67)) % 67) % 67 = 0 := by omega
      rw [hlhs] at hsub
      have hz : (mulH (h % 22) * d) % 67 = 0 := by rw [← mulH_mod22 h]; exact hsub.symm
      exact (mulH_nz ⟨h % 22, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
    simp only [beq_iff_eq, hxy, h2, ite_false]
    rw [hsub, mulH_mod22 h]
    have hcos := (mulH_nz ⟨h % 22, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).2
    rw [hcos]

theorem powH_aut (h u v : Nat) : adj402 (powH h u) (powH h v) = adj402 u v := by
  unfold adj402
  if huv : u = v then
    subst huv; simp
  else
    have hpne : powH h u ≠ powH h v := fun heq => huv (powH_inj h u v heq)
    simp only [beq_iff_eq, huv, hpne, ite_false]
    have hbu := powH_block h u
    have hbv := powH_block h v
    have hmu : powH h u % 67 = (mulH h * (u % 67)) % 67 := by
      unfold powH; have := Nat.mod_lt (mulH h * (u % 67)) (by omega : 0 < 67); omega
    have hmv : powH h v % 67 = (mulH h * (v % 67)) % 67 := by
      unfold powH; have := Nat.mod_lt (mulH h * (v % 67)) (by omega : 0 < 67); omega
    rw [hbu, hbv, hmu, hmv]
    if hxy : v % 67 = u % 67 then
      simp only [hxy, ite_true]
    else
      let d := (v % 67 + 67 - u % 67) % 67
      have hd : d < 67 := Nat.mod_lt _ (by omega)
      have hdnz : d ≠ 0 := by omega
      have hsub := mul_sub_mod67 (mulH h) (u % 67) (v % 67) (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))
      have h2 : (mulH h * (v % 67)) % 67 ≠ (mulH h * (u % 67)) % 67 := by
        intro heq
        rw [heq] at hsub
        have hlhs : ((mulH h * (u % 67)) % 67 + 67 - (mulH h * (u % 67)) % 67) % 67 = 0 := by omega
        rw [hlhs] at hsub
        have hz : (mulH (h % 22) * d) % 67 = 0 := by rw [← mulH_mod22 h]; exact hsub.symm
        exact (mulH_nz ⟨h % 22, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).1 hz
      simp only [hxy, h2, ite_false]
      rw [hsub, mulH_mod22 h]
      exact congrArg (fun c => inS ((v / 67 + 6 - u / 67) % 6) ((c + u / 67) % 3))
        (mulH_nz ⟨h % 22, Nat.mod_lt h (by omega)⟩ ⟨d, hd⟩ hdnz).2

theorem powH_hits_rep : ∀ x : Fin 67, x.val ≠ 0 →
    (mulH (opow67 x.val) * x.val) % 67 =
    (match coset67 x.val with | 0 => 1 | 1 => 2 | _ => 4) := by
  decide

/-! ### Involution `sigma02` Swapping `0 ↔ 2` (`sigma02 = powT 2 ∘ powH 11`) -/

def sigma02 (u : Nat) : Nat := (u / 67) * 67 + (67 + 2 - u % 67) % 67

private theorem sigma02_mod67 : ∀ x : Fin 67,
    ((mulH 11 * x.val) % 67 + 2) % 67 = (67 + 2 - x.val) % 67 := by
  decide

theorem sigma02_eq (u : Nat) : sigma02 u = powT 2 (powH 11 u) := by
  unfold sigma02 powT powH
  have h1 := Nat.mod_lt (mulH 11 * (u % 67)) (by omega : 0 < 67)
  have hdiv : (u / 67 * 67 + (mulH 11 * (u % 67)) % 67) / 67 = u / 67 := by omega
  have hmod : (u / 67 * 67 + (mulH 11 * (u % 67)) % 67) % 67 = (mulH 11 * (u % 67)) % 67 := by omega
  rw [hdiv, hmod, sigma02_mod67 ⟨u % 67, Nat.mod_lt u (by omega)⟩]

theorem sigma02_lt (u : Nat) (hu : u < 402) : sigma02 u < 402 := by
  rw [sigma02_eq]; exact powT_lt 2 _ (powH_lt 11 u hu)

theorem sigma02_inv (u : Nat) : sigma02 (sigma02 u) = u := by
  unfold sigma02
  have h1 := Nat.mod_lt (67 + 2 - u % 67) (by omega : 0 < 67)
  have hdiv : (u / 67 * 67 + (67 + 2 - u % 67) % 67) / 67 = u / 67 := by omega
  have hmod : (u / 67 * 67 + (67 + 2 - u % 67) % 67) % 67 = (67 + 2 - u % 67) % 67 := by omega
  rw [hdiv, hmod]
  have hback : (67 + 2 - (67 + 2 - u % 67) % 67) % 67 = u % 67 := by omega
  rw [hback]; omega

theorem sigma02_aut (u v : Nat) : adj402 (sigma02 u) (sigma02 v) = adj402 u v := by
  rw [sigma02_eq u, sigma02_eq v, powT_aut, powH_aut]

/-! ### Orbit ID Mapping (`oidOf`, `repOf`) & Undirected Blue Edge-Orbit Rank (`uorbRank`) -/

def oidOf (v : Nat) : Nat :=
  let b := v / 67
  let y := v % 67
  if b == 0 then coset67 y
  else if y == 0 then 4 * b - 1
  else 4 * b + coset67 y

def repOf (oid : Nat) : Nat :=
  if oid < 3 then
    match oid with | 0 => 1 | 1 => 2 | _ => 4
  else
    let b := (oid + 1) / 4
    let r := (oid + 1) % 4
    match r with | 0 => b * 67 | 1 => b * 67 + 1 | 2 => b * 67 + 2 | _ => b * 67 + 4

theorem oidOf_lt23 (v : Nat) (hv : v < 402) : oidOf v < 23 := by
  unfold oidOf; dsimp only
  have hb : v / 67 < 6 := by omega
  have hc : coset67 (v % 67) < 3 := coset67_lt3 ⟨v % 67, Nat.mod_lt v (by omega)⟩
  split
  · exact Nat.lt_trans hc (by omega)
  · split <;> omega

theorem powH_preserves_oid (h v : Nat) : oidOf (powH h v) = oidOf v := by
  unfold oidOf
  have hb := powH_block h v
  have hm : powH h v % 67 = (mulH h * (v % 67)) % 67 := by
    unfold powH; have := Nat.mod_lt (mulH h * (v % 67)) (by omega : 0 < 67); omega
  rw [hb, hm]
  if hy : v % 67 = 0 then
    simp [hy]
  else
    have hpr := mulH_nz ⟨h % 22, Nat.mod_lt h (by omega)⟩ ⟨v % 67, Nat.mod_lt v (by omega)⟩ hy
    have hnz : (mulH h * (v % 67)) % 67 ≠ 0 := by rw [mulH_mod22 h]; exact hpr.1
    have hcos : coset67 ((mulH h * (v % 67)) % 67) = coset67 (v % 67) := by rw [mulH_mod22 h]; exact hpr.2
    simp only [beq_iff_eq, hy, hnz, ite_false, hcos]

theorem powH_hits_repOf (v : Nat) (hv : v < 402) (hv0 : v ≠ 0) :
    powH (opow67 (v % 67)) v = repOf (oidOf v) := by
  unfold powH oidOf repOf
  have hb : v / 67 < 6 := by omega
  have hx : v % 67 < 67 := Nat.mod_lt v (by omega)
  if hbz : v / 67 = 0 then
    have hynz : v % 67 ≠ 0 := by omega
    have hhit := powH_hits_rep ⟨v % 67, hx⟩ hynz
    have hc : coset67 (v % 67) < 3 := coset67_lt3 ⟨v % 67, hx⟩
    simp only [hbz, beq_self_eq_true, ite_true, Nat.zero_mul, Nat.zero_add, hc]
    rw [hhit]
  else
    simp only [beq_iff_eq, hbz, ite_false]
    if hyz : v % 67 = 0 then
      simp only [hyz, ite_true, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
      have hge3 : ¬ (4 * (v / 67) - 1 < 3) := by omega
      have hdiv : (4 * (v / 67) - 1 + 1) / 4 = v / 67 := by omega
      have hmod : (4 * (v / 67) - 1 + 1) % 4 = 0 := by omega
      simp [hge3, hdiv, hmod]
    else
      simp only [hyz, ite_false]
      have hhit := powH_hits_rep ⟨v % 67, hx⟩ hyz
      have hc : coset67 (v % 67) < 3 := coset67_lt3 ⟨v % 67, hx⟩
      have hge3 : ¬ (4 * (v / 67) + coset67 (v % 67) < 3) := by omega
      have hdiv : (4 * (v / 67) + coset67 (v % 67) + 1) / 4 = v / 67 := by omega
      have hmod : (4 * (v / 67) + coset67 (v % 67) + 1) % 4 = coset67 (v % 67) + 1 := by omega
      simp only [hge3, ite_false, hdiv, hmod]
      rw [hhit]
      cases hcv : coset67 (v % 67) with
      | zero => rfl
      | succ c1 => cases c1 with | zero => rfl | succ c2 => cases c2 with | zero => rfl | succ _ => omega

/-- Undirected blue edge-orbit rank `0..9` (`10` for red/diagonal edges). -/
def rankOfOid (o : Nat) : Nat :=
  match o with
  | 1 => 0
  | 5 | 22 => 1
  | 6 | 20 => 2
  | 8 | 18 => 3
  | 9 | 16 => 4
  | 2 => 5
  | 12 => 6
  | 13 => 7
  | 11 | 19 => 8
  | 15 => 9
  | _ => 10

def uorbRank (u v : Nat) : Nat := rankOfOid (edgeOid u v)

/-- Forward-oriented directed edge-orbit IDs (canonical direction for each of the 10 blue ranks). -/
def isFwdOid (o : Nat) : Bool :=
  match o with
  | 1 | 5 | 6 | 8 | 9 | 2 | 12 | 13 | 11 | 15 => true
  | _ => false

/-- Canonical neighbor `rankRep r` of vertex `0` for each undirected blue edge rank `r ∈ 0..9`. -/
def rankRep (r : Nat) : Nat :=
  match r with
  | 0 => 2 | 1 => 69 | 2 => 71 | 3 => 135 | 4 => 136
  | 5 => 4 | 6 => 202 | 7 => 203 | 8 => 134 | 9 => 201
  | _ => 0

private theorem rankOfOid_symm_aux : ∀ a b : Fin 6, ∀ c : Fin 3,
    rankOfOid (((b.val + 6 - a.val) % 6) * 4 + (c.val + a.val) % 3) =
    rankOfOid (((a.val + 6 - b.val) % 6) * 4 + (c.val + b.val) % 3) := by
  decide

private theorem rankOfOid_symm_zero : ∀ a b : Fin 6,
    rankOfOid (((b.val + 6 - a.val) % 6) * 4 + 3) =
    rankOfOid (((a.val + 6 - b.val) % 6) * 4 + 3) := by
  decide

theorem uorbRank_symm (u v : Nat) (hu : u < 402) (hv : v < 402) :
    uorbRank u v = uorbRank v u := by
  unfold uorbRank edgeOid
  dsimp only
  have ha : u / 67 < 6 := by omega
  have hb : v / 67 < 6 := by omega
  if hxy : v % 67 = u % 67 then
    simp only [hxy, beq_self_eq_true, ite_true]
    exact rankOfOid_symm_zero ⟨u / 67, ha⟩ ⟨v / 67, hb⟩
  else
    have hyx : u % 67 ≠ v % 67 := Ne.symm hxy
    simp only [beq_iff_eq, hxy, hyx, ite_false]
    let d := (v % 67 + 67 - u % 67) % 67
    have hd : d < 67 := Nat.mod_lt _ (by omega)
    have hneg : (u % 67 + 67 - v % 67) % 67 = (67 - d) % 67 := by omega
    rw [hneg, coset67_neg ⟨d, hd⟩]
    exact rankOfOid_symm_aux ⟨u / 67, ha⟩ ⟨v / 67, hb⟩ ⟨coset67 d, coset67_lt3 ⟨d, hd⟩⟩

theorem uorbRank_powT (t u v : Nat) : uorbRank (powT t u) (powT t v) = uorbRank u v := by
  unfold uorbRank; rw [powT_edgeOid]

theorem uorbRank_powR (r u v : Nat) (hu : u < 402) (hv : v < 402) :
    uorbRank (powR r u) (powR r v) = uorbRank u v := by
  unfold uorbRank; rw [powR_edgeOid r u v hu hv]

theorem uorbRank_powH (h u v : Nat) : uorbRank (powH h u) (powH h v) = uorbRank u v := by
  unfold uorbRank; rw [powH_edgeOid]

private theorem blue_rank_fwd_aux : ∀ a b : Fin 6, ∀ c : Fin 3,
    inS ((b.val + 6 - a.val) % 6) ((c.val + a.val) % 3) = false →
    rankOfOid (((b.val + 6 - a.val) % 6) * 4 + (c.val + a.val) % 3) < 10 ∧
    (isFwdOid (((b.val + 6 - a.val) % 6) * 4 + (c.val + a.val) % 3) = true ∨
     isFwdOid (((a.val + 6 - b.val) % 6) * 4 + (c.val + b.val) % 3) = true) := by
  decide

private theorem blue_rank_fwd_zero : ∀ a b : Fin 6, a ≠ b →
    inS ((b.val + 6 - a.val) % 6) 3 = false →
    rankOfOid (((b.val + 6 - a.val) % 6) * 4 + 3) < 10 ∧
    (isFwdOid (((b.val + 6 - a.val) % 6) * 4 + 3) = true ∨
     isFwdOid (((a.val + 6 - b.val) % 6) * 4 + 3) = true) := by
  decide

theorem blue_edge_rank_fwd (u v : Nat) (hu : u < 402) (hv : v < 402) (hne : u ≠ v)
    (hblue : adj402 u v = false) :
    uorbRank u v < 10 ∧ (isFwdOid (edgeOid u v) = true ∨ isFwdOid (edgeOid v u) = true) := by
  unfold adj402 at hblue
  simp only [beq_iff_eq, hne, ite_false] at hblue
  unfold uorbRank edgeOid
  dsimp only
  have ha : u / 67 < 6 := by omega
  have hb : v / 67 < 6 := by omega
  if hxy : v % 67 = u % 67 then
    have hab : u / 67 ≠ v / 67 := by omega
    simp only [hxy, beq_self_eq_true, ite_true] at hblue ⊢
    exact blue_rank_fwd_zero ⟨u / 67, ha⟩ ⟨v / 67, hb⟩ (fun h => hab (congrArg Fin.val h)) hblue
  else
    have hyx : u % 67 ≠ v % 67 := Ne.symm hxy
    simp only [beq_iff_eq, hxy, hyx, ite_false] at hblue ⊢
    let d := (v % 67 + 67 - u % 67) % 67
    have hd : d < 67 := Nat.mod_lt _ (by omega)
    have hneg : (u % 67 + 67 - v % 67) % 67 = (67 - d) % 67 := by omega
    rw [hneg, coset67_neg ⟨d, hd⟩]
    exact blue_rank_fwd_aux ⟨u / 67, ha⟩ ⟨v / 67, hb⟩ ⟨coset67 d, coset67_lt3 ⟨d, hd⟩⟩ hblue

theorem fwd_hits_rankRep : ∀ v : Fin 402, v.val ≠ 0 →
    isFwdOid (edgeOid 0 v.val) = true →
    repOf (oidOf v.val) = rankRep (uorbRank 0 v.val) := by
  decide

end LeapsInBounds.Proofs.Ramsey615
