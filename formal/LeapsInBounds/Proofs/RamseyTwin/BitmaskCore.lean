import LeapsInBounds.Proofs.RamseyTwin.CertCore

/-!
# RamseyTwin.BitmaskCore — Pure-Kernel GMP-Bitmask Certificate, Compact Stream, and S₃ Orbit Verifier

Provides three verified pure-kernel clique-exclusion engines:
1. `checkMaskCert_sound`: explicit branch-and-bound + independent-set cover certificates (`MaskCert`).
2. `checkStream_sound`: 1-byte-per-node packed peel stream with pure-kernel greedy leaf covers
   (`greedyTopCover` + `peelTopIndep`), eliminating stored cover data (~30× smaller proof terms).
3. `noCliqueMask_of_s3_orbits`: order-6 `S₃` orbit-automorphism reduction on 6-vertex orbits
   (`orbit o = {6*o, ..., 6*o+5}`), cutting `Paley(797) CN_R(0,1)` verification by another ~4×.
-/

namespace LeapsInBounds.Proofs.RamseyTwin

def NoCliqueMask (adjRow : Nat → Nat) (k : Nat) (mask : Nat) : Prop :=
  ∀ g : Fin k → Nat,
    (∀ i : Fin k, mask.testBit (g i) = true) →
    (∀ i j : Fin k, i ≠ j → g i ≠ g j) →
    (∀ i j : Fin k, i ≠ j → (adjRow (g i)).testBit (g j) = true) →
    False

def bitOf (v : Nat) : Nat := 1 <<< v

theorem testBit_bitOf (v x : Nat) : (bitOf v).testBit x = decide (x = v) := by
  unfold bitOf
  rw [Nat.testBit_shiftLeft]
  by_cases h : x ≥ v
  · by_cases hxv : x = v
    · subst hxv; simp
    · have hne : x - v ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp only [h, decide_true, Bool.true_and, hxv, decide_false, hk]
      simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
      have hle : 1 / 2 ^ k ≤ 1 := Nat.div_le_self 1 (2 ^ k)
      have hdiv : (1 / 2 ^ k) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  · have hne : x ≠ v := by omega
    simp [h, hne]

private theorem testBit_two_pow (v x : Nat) : (Nat.pow 2 v).testBit x = decide (x = v) := by
  have heq : Nat.pow 2 v = bitOf v := by
    unfold bitOf
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    rfl
  rw [heq]
  exact testBit_bitOf v x

def clearBit (mask v : Nat) : Nat :=
  if mask.testBit v then mask ^^^ (bitOf v) else mask

private theorem testBit_clearBit_ne (mask v x : Nat) (hne : x ≠ v) :
    (clearBit mask v).testBit x = mask.testBit x := by
  unfold clearBit
  split
  · rw [Nat.testBit_xor, testBit_bitOf]; simp [hne]
  · rfl

private theorem and_eq_zero_testBit {a b : Nat} (h : (a &&& b) = 0) (x : Nat) :
    a.testBit x = true → b.testBit x = false := by
  intro ha
  have h0 : (a &&& b).testBit x = false := by rw [h]; exact Nat.zero_testBit x
  rw [Nat.testBit_and, ha] at h0
  simpa using h0

/-! ### Part 1: Explicit `MaskCert` Checker -/

inductive MaskCert where
  | cover (classes : List (List Nat)) : MaskCert
  | peel (v : Nat) (withV withoutV : MaskCert) : MaskCert

def checkIndep (adjRow : Nat → Nat) : Nat → List Nat → Option Nat
  | acc, [] => some acc
  | acc, v :: vs =>
    if acc == 0 then checkIndep adjRow (bitOf v) vs
    else if (acc &&& adjRow v) == 0 then checkIndep adjRow (acc ||| bitOf v) vs
    else none

private theorem checkIndep_sound (adjRow : Nat → Nat)
    (hsym : ∀ u w, (adjRow u).testBit w = (adjRow w).testBit u) :
    ∀ (vs : List Nat) (acc res : Nat),
      checkIndep adjRow acc vs = some res →
      (∀ u w, acc.testBit u = true → acc.testBit w = true → u ≠ w → (adjRow u).testBit w = false) →
      (∀ u w, res.testBit u = true → res.testBit w = true → u ≠ w → (adjRow u).testBit w = false)
  | [], acc, res, h, hacc => by simp only [checkIndep] at h; cases h; exact hacc
  | v :: vs, acc, res, h, hacc => by
    simp only [checkIndep] at h
    split at h
    · refine checkIndep_sound adjRow hsym vs (bitOf v) res h ?_
      intro u w hu hw hne
      rw [testBit_bitOf, decide_eq_true_eq] at hu hw
      exact absurd (hu.trans hw.symm) hne
    · split at h
      · next _ hzero =>
        have hz : (acc &&& adjRow v) = 0 := eq_of_beq hzero
        refine checkIndep_sound adjRow hsym vs (acc ||| bitOf v) res h ?_
        intro u w hu hw hne
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bitOf, decide_eq_true_eq] at hu hw
        rcases hu with hu | rfl
        · rcases hw with hw | rfl
          · exact hacc u w hu hw hne
          · rw [hsym]; exact and_eq_zero_testBit hz u hu
        · rcases hw with hw | rfl
          · exact and_eq_zero_testBit hz w hw
          · exact absurd rfl hne
      · cases h

def checkCoverGo (adjRow : Nat → Nat) : List (List Nat) → Option (List Nat)
  | [] => some []
  | c :: cs =>
    match checkIndep adjRow 0 c with
    | none => none
    | some cm =>
      match checkCoverGo adjRow cs with
      | none => none
      | some cms => some (cm :: cms)

def unionMasks : List Nat → Nat
  | [] => 0
  | m :: ms => m ||| unionMasks ms

private theorem checkCoverGo_len (adjRow : Nat → Nat) :
    ∀ (cs : List (List Nat)) (cms : List Nat),
      checkCoverGo adjRow cs = some cms → cms.length = cs.length
  | [], cms, h => by simp [checkCoverGo] at h; cases h; rfl
  | c :: cs, cms, h => by
    simp only [checkCoverGo] at h
    cases h1 : checkIndep adjRow 0 c with
    | none => simp [h1] at h
    | some cm =>
      simp only [h1] at h
      cases h2 : checkCoverGo adjRow cs with
      | none => simp [h2] at h
      | some rest => simp only [h2] at h; cases h; simp [checkCoverGo_len adjRow cs rest h2]

private theorem checkCoverGo_indep (adjRow : Nat → Nat)
    (hsym : ∀ u w, (adjRow u).testBit w = (adjRow w).testBit u) :
    ∀ (cs : List (List Nat)) (cms : List Nat),
      checkCoverGo adjRow cs = some cms →
      ∀ (i : Fin cms.length) (u w : Nat),
        cms[i.val].testBit u = true → cms[i.val].testBit w = true → u ≠ w → (adjRow u).testBit w = false
  | [], cms, h, i => by simp [checkCoverGo] at h; cases h; exact Fin.elim0 i
  | c :: cs, cms, h, i => by
    simp only [checkCoverGo] at h
    cases h1 : checkIndep adjRow 0 c with
    | none => simp [h1] at h
    | some cm =>
      simp only [h1] at h
      cases h2 : checkCoverGo adjRow cs with
      | none => simp [h2] at h
      | some rest =>
        simp only [h2] at h
        cases h
        intro u w hu hw hne
        cases i with
        | mk val hlt =>
          cases val with
          | zero =>
            refine checkIndep_sound adjRow hsym c 0 cm h1 ?_ u w hu hw hne
            intro a _ ha; simp [Nat.zero_testBit] at ha
          | succ val' =>
            exact checkCoverGo_indep adjRow hsym cs rest h2 ⟨val', Nat.lt_of_succ_lt_succ hlt⟩ u w hu hw hne

private def findMaskBit (x : Nat) : (cms : List Nat) → (unionMasks cms).testBit x = true → Fin cms.length
  | [], h => by simp [unionMasks, Nat.zero_testBit] at h
  | m :: ms, h =>
    if hm : m.testBit x = true then ⟨0, Nat.zero_lt_succ _⟩
    else
      have hrest : (unionMasks ms).testBit x = true := by
        simp only [unionMasks, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact absurd h1 hm
        · exact h2
      let r := findMaskBit x ms hrest
      ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

private theorem get_findMaskBit (x : Nat) :
    ∀ (cms : List Nat) (h : (unionMasks cms).testBit x = true),
      cms[(findMaskBit x cms h).val].testBit x = true
  | [], h => by simp [unionMasks, Nat.zero_testBit] at h
  | m :: ms, h => by
    unfold findMaskBit
    split
    · next hm => exact hm
    · next hm => exact get_findMaskBit x ms _

def checkMaskCert (adjRow : Nat → Nat) : Nat → Nat → MaskCert → Bool
  | k, mask, .cover cs =>
    if decide (cs.length < k) then
      match checkCoverGo adjRow cs with
      | none => false
      | some cms => (mask &&& unionMasks cms) == mask
    else false
  | 0, _, .peel _ _ _ => false
  | k + 1, mask, .peel v withV withoutV =>
    let rest := clearBit mask v
    let nbrs := rest &&& adjRow v
    checkMaskCert adjRow k nbrs withV && checkMaskCert adjRow (k + 1) rest withoutV

private def findCliqueVal {n : Nat} (g : Fin n → Nat) (target : Nat) :
    (m : Nat) → m ≤ n → Option (Fin n)
  | 0, _ => none
  | m + 1, hm =>
    if g ⟨m, hm⟩ == target then some ⟨m, hm⟩
    else findCliqueVal g target m (Nat.le_of_lt hm)

private theorem findCliqueVal_some {n : Nat} (g : Fin n → Nat) (target : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (idx : Fin n),
      findCliqueVal g target m hm = some idx → g idx = target
  | 0, _, _, h => by cases h
  | m + 1, hm, idx, h => by
    simp only [findCliqueVal] at h
    split at h
    · next heq => cases h; exact eq_of_beq heq
    · exact findCliqueVal_some g target m (Nat.le_of_lt hm) idx h

private theorem findCliqueVal_none {n : Nat} (g : Fin n → Nat) (target : Nat) :
    ∀ (m : Nat) (hm : m ≤ n),
      findCliqueVal g target m hm = none → ∀ i : Fin n, i.val < m → g i ≠ target
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, hnone, i, hi => by
    simp only [findCliqueVal] at hnone
    split at hnone
    · cases hnone
    · next hne =>
      if him : i.val = m then
        have hieq : i = ⟨m, hm⟩ := Fin.ext him
        subst hieq
        intro hgeq; exact absurd (beq_iff_eq.mpr hgeq) hne
      else
        exact findCliqueVal_none g target m (Nat.le_of_lt hm) hnone i
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) him)

private def fIns (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if h : i.val < pivot.val then ⟨i.val, Nat.lt_trans h pivot.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem fIns_ne (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : fIns m pivot i ≠ pivot := by
  unfold fIns; split
  · next h => intro heq; have hv : i.val = pivot.val := congrArg Fin.val heq; omega
  · next h => intro heq; have hv : i.val + 1 = pivot.val := congrArg Fin.val heq; omega

private theorem fIns_inj (m : Nat) (pivot : Fin (m + 1)) {i j : Fin m}
    (h : fIns m pivot i = fIns m pivot j) : i = j := by
  unfold fIns at h; split at h <;> split at h
  · exact Fin.ext (Fin.mk.inj h)
  · have hv : i.val = j.val + 1 := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

theorem checkMaskCert_sound (adjRow : Nat → Nat)
    (hsym : ∀ u w, (adjRow u).testBit w = (adjRow w).testBit u) :
    ∀ (k : Nat) (mask : Nat) (cert : MaskCert),
      checkMaskCert adjRow k mask cert = true → NoCliqueMask adjRow k mask
  | k, mask, .cover cs, h => by
    simp only [checkMaskCert] at h
    split at h
    · next hlt =>
      have hlt' : cs.length < k := of_decide_eq_true hlt
      cases hc : checkCoverGo adjRow cs with
      | none => simp [hc] at h
      | some cms =>
        simp only [hc] at h
        have hcov : (mask &&& unionMasks cms) = mask := eq_of_beq h
        have hlen : cms.length = cs.length := checkCoverGo_len adjRow cs cms hc
        have hkm : cms.length < k := by omega
        intro g hmem hinj hadj
        have hunion : ∀ i : Fin k, (unionMasks cms).testBit (g i) = true := by
          intro i
          have h1 : (mask &&& unionMasks cms).testBit (g i) = true := by rw [hcov]; exact hmem i
          rw [Nat.testBit_and, Bool.and_eq_true] at h1
          exact h1.2
        let colOf : Fin k → Fin cms.length := fun i => findMaskBit (g i) cms (hunion i)
        obtain ⟨i, j, hij, hceq⟩ := pigeonhole_lt hkm colOf
        have hgi : cms[(colOf i).val].testBit (g i) = true := get_findMaskBit (g i) cms (hunion i)
        have hgj0 : cms[(colOf j).val].testBit (g j) = true := get_findMaskBit (g j) cms (hunion j)
        have hv : (colOf i).val = (colOf j).val := congrArg Fin.val hceq
        have hgj : cms[(colOf i).val].testBit (g j) = true := by simpa [hv] using hgj0
        have hfalse := checkCoverGo_indep adjRow hsym cs cms hc (colOf i) (g i) (g j) hgi hgj (hinj i j hij)
        have htrue := hadj i j hij
        rw [hfalse] at htrue; cases htrue
    · cases h
  | 0, _, .peel _ _ _, h => by simp [checkMaskCert] at h
  | k + 1, mask, .peel v withV withoutV, h => by
    simp only [checkMaskCert, Bool.and_eq_true] at h
    have ihWith := checkMaskCert_sound adjRow hsym k _ withV h.1
    have ihWithout := checkMaskCert_sound adjRow hsym (k + 1) _ withoutV h.2
    intro g hmem hinj hadj
    match hf : findCliqueVal g v (k + 1) (Nat.le_refl _) with
    | none =>
      refine ihWithout g ?_ hinj hadj
      intro i
      rw [testBit_clearBit_ne mask v (g i) (findCliqueVal_none g v (k + 1) (Nat.le_refl _) hf i i.isLt)]
      exact hmem i
    | some i0 =>
      have hgi0 : g i0 = v := findCliqueVal_some g v (k + 1) (Nat.le_refl _) i0 hf
      let g' : Fin k → Nat := fun j => g (fIns k i0 j)
      refine ihWith g' ?_ ?_ ?_
      · intro j
        have hne : fIns k i0 j ≠ i0 := fIns_ne k i0 j
        have hgv : g' j ≠ v := by rw [← hgi0]; exact hinj _ _ hne
        have hadj_v : (adjRow v).testBit (g' j) = true := by
          rw [← hgi0]; exact hadj i0 _ (Ne.symm hne)
        rw [Nat.testBit_and, Bool.and_eq_true, testBit_clearBit_ne mask v (g' j) hgv]
        exact ⟨hmem _, hadj_v⟩
      · intro a b hab; exact hinj _ _ (fun heq => hab (fIns_inj k i0 heq))
      · intro a b hab; exact hadj _ _ (fun heq => hab (fIns_inj k i0 heq))

/-! ### Part 2: Compact 1-Byte-Per-Node Peel Stream + Pure-Kernel Greedy Leaf Cover -/

@[inline] def fastLog2_8 (m : Nat) : Nat :=
  match Nat.beq (Nat.div m 16) 0 with
  | false =>
    let m1 := Nat.div m 16
    match Nat.beq (Nat.div m1 4) 0 with
    | false =>
      match Nat.beq (Nat.div m1 8) 0 with
      | false => 7
      | true => 6
    | true =>
      match Nat.beq (Nat.div m1 2) 0 with
      | false => 5
      | true => 4
  | true =>
    match Nat.beq (Nat.div m 4) 0 with
    | false =>
      match Nat.beq (Nat.div m 8) 0 with
      | false => 3
      | true => 2
    | true =>
      match Nat.beq (Nat.div m 2) 0 with
      | false => 1
      | true => 0

def fastLog2 (m : Nat) : Nat :=
  match Nat.beq (Nat.div m 340282366920938463463374607431768211456) 0 with
  | false =>
    let m1 := Nat.div m 340282366920938463463374607431768211456
    match Nat.beq (Nat.div m1 18446744073709551616) 0 with
    | false =>
      let m2 := Nat.div m1 18446744073709551616
      match Nat.beq (Nat.div m2 4294967296) 0 with
      | false =>
        let m3 := Nat.div m2 4294967296
        match Nat.beq (Nat.div m3 65536) 0 with
        | false =>
          let m4 := Nat.div m3 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 248 + fastLog2_8 (Nat.div m4 256)
          | true => 240 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m3 256) 0 with
          | false => 232 + fastLog2_8 (Nat.div m3 256)
          | true => 224 + fastLog2_8 m3
      | true =>
        match Nat.beq (Nat.div m2 65536) 0 with
        | false =>
          let m4 := Nat.div m2 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 216 + fastLog2_8 (Nat.div m4 256)
          | true => 208 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m2 256) 0 with
          | false => 200 + fastLog2_8 (Nat.div m2 256)
          | true => 192 + fastLog2_8 m2
    | true =>
      match Nat.beq (Nat.div m1 4294967296) 0 with
      | false =>
        let m3 := Nat.div m1 4294967296
        match Nat.beq (Nat.div m3 65536) 0 with
        | false =>
          let m4 := Nat.div m3 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 184 + fastLog2_8 (Nat.div m4 256)
          | true => 176 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m3 256) 0 with
          | false => 168 + fastLog2_8 (Nat.div m3 256)
          | true => 160 + fastLog2_8 m3
      | true =>
        match Nat.beq (Nat.div m1 65536) 0 with
        | false =>
          let m4 := Nat.div m1 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 152 + fastLog2_8 (Nat.div m4 256)
          | true => 144 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m1 256) 0 with
          | false => 136 + fastLog2_8 (Nat.div m1 256)
          | true => 128 + fastLog2_8 m1
  | true =>
    match Nat.beq (Nat.div m 18446744073709551616) 0 with
    | false =>
      let m2 := Nat.div m 18446744073709551616
      match Nat.beq (Nat.div m2 4294967296) 0 with
      | false =>
        let m3 := Nat.div m2 4294967296
        match Nat.beq (Nat.div m3 65536) 0 with
        | false =>
          let m4 := Nat.div m3 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 120 + fastLog2_8 (Nat.div m4 256)
          | true => 112 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m3 256) 0 with
          | false => 104 + fastLog2_8 (Nat.div m3 256)
          | true => 96 + fastLog2_8 m3
      | true =>
        match Nat.beq (Nat.div m2 65536) 0 with
        | false =>
          let m4 := Nat.div m2 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 88 + fastLog2_8 (Nat.div m4 256)
          | true => 80 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m2 256) 0 with
          | false => 72 + fastLog2_8 (Nat.div m2 256)
          | true => 64 + fastLog2_8 m2
    | true =>
      match Nat.beq (Nat.div m 4294967296) 0 with
      | false =>
        let m3 := Nat.div m 4294967296
        match Nat.beq (Nat.div m3 65536) 0 with
        | false =>
          let m4 := Nat.div m3 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 56 + fastLog2_8 (Nat.div m4 256)
          | true => 48 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m3 256) 0 with
          | false => 40 + fastLog2_8 (Nat.div m3 256)
          | true => 32 + fastLog2_8 m3
      | true =>
        match Nat.beq (Nat.div m 65536) 0 with
        | false =>
          let m4 := Nat.div m 65536
          match Nat.beq (Nat.div m4 256) 0 with
          | false => 24 + fastLog2_8 (Nat.div m4 256)
          | true => 16 + fastLog2_8 m4
        | true =>
          match Nat.beq (Nat.div m 256) 0 with
          | false => 8 + fastLog2_8 (Nat.div m 256)
          | true => fastLog2_8 m

/-- Builds a guaranteed-independent subset of `avail` by peeling high bits via `fastLog2`.
    Explicitly guards `(acc &&& adj v) == 0`, so soundness requires zero lemmas about `fastLog2`. -/
def peelTopIndep (adj : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, avail, acc =>
    match Nat.beq avail 0 with
    | true => acc
    | false =>
      let v := fastLog2 avail
      let b := Nat.pow 2 v
      match Nat.beq (acc &&& adj v) 0 with
      | true =>
        let nb := avail &&& adj v
        let avail' := (avail &&& (avail ^^^ b)) &&& (avail ^^^ nb)
        peelTopIndep adj fuel avail' (acc ||| b)
      | false => acc

private theorem peelTopIndep_indep (adj : Nat → Nat)
    (hsym : ∀ u w, (adj u).testBit w = (adj w).testBit u) :
    ∀ (fuel avail acc : Nat),
      (∀ u w, acc.testBit u = true → acc.testBit w = true → u ≠ w → (adj u).testBit w = false) →
      ∀ u w, (peelTopIndep adj fuel avail acc).testBit u = true →
             (peelTopIndep adj fuel avail acc).testBit w = true → u ≠ w → (adj u).testBit w = false
  | 0, _, _, hacc => hacc
  | fuel + 1, avail, acc, hacc => by
    unfold peelTopIndep
    cases h0 : Nat.beq avail 0
    · dsimp only
      cases hz : Nat.beq (acc &&& adj (fastLog2 avail)) 0
      · exact hacc
      · have hzero : (acc &&& adj (fastLog2 avail)) = 0 := Nat.eq_of_beq_eq_true hz
        refine peelTopIndep_indep adj hsym fuel _ (acc ||| Nat.pow 2 (fastLog2 avail)) ?_
        intro u w hu hw hne
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_two_pow, decide_eq_true_eq] at hu hw
        rcases hu with hu | rfl
        · rcases hw with hw | rfl
          · exact hacc u w hu hw hne
          · rw [hsym]; exact and_eq_zero_testBit hzero u hu
        · rcases hw with hw | rfl
          · exact and_eq_zero_testBit hzero w hw
          · exact absurd rfl hne
    · exact hacc

def greedyTopCover (adj : Nat → Nat) : Nat → Nat → Bool
  | 0, rem => Nat.beq rem 0
  | c + 1, rem =>
    match Nat.beq rem 0 with
    | true => true
    | false =>
      let cls := peelTopIndep adj 32 rem 0
      greedyTopCover adj c (rem &&& (rem ^^^ cls))

private def findBitInClique {n : Nat} (g : Fin n → Nat) (cls : Nat) :
    (m : Nat) → m ≤ n → Option (Fin n)
  | 0, _ => none
  | m + 1, hm =>
    if cls.testBit (g ⟨m, hm⟩) then some ⟨m, hm⟩
    else findBitInClique g cls m (Nat.le_of_lt hm)

private theorem findBitInClique_some {n : Nat} (g : Fin n → Nat) (cls : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (idx : Fin n),
      findBitInClique g cls m hm = some idx → cls.testBit (g idx) = true
  | 0, _, _, h => by cases h
  | m + 1, hm, idx, h => by
    simp only [findBitInClique] at h
    split at h
    · next ht => cases h; exact ht
    · exact findBitInClique_some g cls m (Nat.le_of_lt hm) idx h

private theorem findBitInClique_none {n : Nat} (g : Fin n → Nat) (cls : Nat) :
    ∀ (m : Nat) (hm : m ≤ n),
      findBitInClique g cls m hm = none → ∀ i : Fin n, i.val < m → cls.testBit (g i) = false
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, hnone, i, hi => by
    simp only [findBitInClique] at hnone
    split at hnone
    · cases hnone
    · next hf =>
      if him : i.val = m then
        have hieq : i = ⟨m, hm⟩ := Fin.ext him
        subst hieq
        cases hval : cls.testBit (g ⟨m, hm⟩)
        · rfl
        · exact absurd hval hf
      else
        exact findBitInClique_none g cls m (Nat.le_of_lt hm) hnone i
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) him)

private theorem testBit_mask_diff (rem cls x : Nat) (hr : rem.testBit x = true)
    (hc : cls.testBit x = false) :
    (rem &&& (rem ^^^ cls)).testBit x = true := by
  rw [Nat.testBit_and, Nat.testBit_xor, hr, hc]; rfl

private theorem greedyTopCover_sound (adj : Nat → Nat)
    (hsym : ∀ u w, (adj u).testBit w = (adj w).testBit u) :
    ∀ (c rem : Nat), greedyTopCover adj c rem = true → NoCliqueMask adj (c + 1) rem
  | 0, rem, h => by
    simp only [greedyTopCover] at h
    have h0 : rem = 0 := Nat.eq_of_beq_eq_true h
    intro g hmem _ _
    have hm := hmem ⟨0, Nat.zero_lt_succ 0⟩
    rw [h0, Nat.zero_testBit] at hm; cases hm
  | c + 1, rem, h => by
    simp only [greedyTopCover] at h
    cases h0 : Nat.beq rem 0
    · simp only [h0] at h
      let cls := peelTopIndep adj 32 rem 0
      have hcls_indep : ∀ u w, cls.testBit u = true → cls.testBit w = true → u ≠ w → (adj u).testBit w = false :=
        peelTopIndep_indep adj hsym 32 rem 0 (fun a _ ha => by simp [Nat.zero_testBit] at ha)
      have ih := greedyTopCover_sound adj hsym c (rem &&& (rem ^^^ cls)) h
      intro g hmem hinj hadj
      match hf : findBitInClique g cls (c + 2) (Nat.le_refl _) with
      | none =>
        let g' : Fin (c + 1) → Nat := fun j => g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩
        refine ih g' ?_ ?_ ?_
        · intro j
          exact testBit_mask_diff rem cls (g' j) (hmem _)
            (findBitInClique_none g cls (c + 2) (Nat.le_refl _) hf _ (Nat.lt_trans j.isLt (Nat.lt_succ_self _)))
        · intro a b hab; exact hinj _ _ (fun heq => hab (Fin.ext (Fin.mk.inj heq)))
        · intro a b hab; exact hadj _ _ (fun heq => hab (Fin.ext (Fin.mk.inj heq)))
      | some i0 =>
        have hi0 : cls.testBit (g i0) = true := findBitInClique_some g cls (c + 2) (Nat.le_refl _) i0 hf
        let g' : Fin (c + 1) → Nat := fun j => g (fIns (c + 1) i0 j)
        refine ih g' ?_ ?_ ?_
        · intro j
          have hne : fIns (c + 1) i0 j ≠ i0 := fIns_ne (c + 1) i0 j
          have hnotcls : cls.testBit (g' j) = false := by
            cases hval : cls.testBit (g' j)
            · rfl
            · exfalso
              have hfalse := hcls_indep (g i0) (g' j) hi0 hval (hinj _ _ (Ne.symm hne))
              have htrue := hadj i0 (fIns (c + 1) i0 j) (Ne.symm hne)
              rw [hfalse] at htrue; cases htrue
          exact testBit_mask_diff rem cls (g' j) (hmem _) hnotcls
        · intro a b hab; exact hinj _ _ (fun heq => hab (fIns_inj (c + 1) i0 heq))
        · intro a b hab; exact hadj _ _ (fun heq => hab (fIns_inj (c + 1) i0 heq))
    · have hrem : rem = 0 := Nat.eq_of_beq_eq_true h0
      intro g hmem _ _
      have hm := hmem ⟨0, Nat.zero_lt_succ _⟩
      rw [hrem, Nat.zero_testBit] at hm; cases hm

inductive StreamRes where
  | fail : StreamRes
  | ok (cur : Nat) (chunks : List Nat) : StreamRes

def checkStream (adj : Nat → Nat) : Nat → Nat → Nat → Nat → List Nat → StreamRes
  | 0, _, _, _, _ => .fail
  | fuel + 1, k, mask, cur, chunks =>
    let tok := Nat.mod cur 256
    match Nat.beq tok 255 with
    | true =>
      match chunks with
      | [] => .fail
      | c :: cs => checkStream adj fuel k mask c cs
    | false =>
      let cur1 := Nat.div cur 256
      match Nat.beq tok 0 with
      | true =>
        match k with
        | 0 => .fail
        | k' + 1 =>
          match greedyTopCover adj k' mask with
          | true => .ok cur1 chunks
          | false => .fail
      | false =>
        let v := tok - 1
        match k with
        | 0 => .fail
        | k' + 1 =>
          match checkStream adj fuel k' (mask &&& adj v) cur1 chunks with
          | .fail => .fail
          | .ok cur2 chunks2 =>
            let b := Nat.pow 2 v
            checkStream adj fuel (k' + 1) (mask &&& (mask ^^^ b)) cur2 chunks2

def checkStreamOk (adj : Nat → Nat) (fuel k mask : Nat) (chunks : List Nat) : Bool :=
  match checkStream adj fuel k mask 255 chunks with
  | .ok _ _ => true
  | .fail => false

private theorem checkStream_sound_aux (adj : Nat → Nat)
    (hsym : ∀ u w, (adj u).testBit w = (adj w).testBit u) :
    ∀ (fuel k mask cur : Nat) (chunks : List Nat) (cur' : Nat) (chunks' : List Nat),
      checkStream adj fuel k mask cur chunks = .ok cur' chunks' →
      NoCliqueMask adj k mask
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, k, mask, cur, chunks, cur', chunks', h => by
    unfold checkStream at h
    dsimp only at h
    cases hff : Nat.beq (Nat.mod cur 256) 255
    · rw [hff] at h; dsimp only at h
      cases h0 : Nat.beq (Nat.mod cur 256) 0
      · rw [h0] at h; dsimp only at h
        cases k with
        | zero => cases h
        | succ k' =>
          dsimp only at h
          cases hw : checkStream adj fuel k' (mask &&& adj (Nat.mod cur 256 - 1)) (Nat.div cur 256) chunks with
          | fail => rw [hw] at h; cases h
          | ok cur2 chunks2 =>
            rw [hw] at h; dsimp only at h
            have ihWith := checkStream_sound_aux adj hsym fuel k' _ _ _ _ _ hw
            have ihWithout := checkStream_sound_aux adj hsym fuel (k' + 1) _ _ _ _ _ h
            let v := Nat.mod cur 256 - 1
            intro g hmem hinj hadj
            match hf : findCliqueVal g v (k' + 1) (Nat.le_refl _) with
            | none =>
              refine ihWithout g ?_ hinj hadj
              intro i
              have hne : g i ≠ v := findCliqueVal_none g v (k' + 1) (Nat.le_refl _) hf i i.isLt
              have htb : (Nat.pow 2 v).testBit (g i) = false := by
                rw [testBit_two_pow, decide_eq_false hne]
              exact testBit_mask_diff mask (Nat.pow 2 v) (g i) (hmem i) htb
            | some i0 =>
              have hgi0 : g i0 = v := findCliqueVal_some g v (k' + 1) (Nat.le_refl _) i0 hf
              let g' : Fin k' → Nat := fun j => g (fIns k' i0 j)
              refine ihWith g' ?_ ?_ ?_
              · intro j
                have hne : fIns k' i0 j ≠ i0 := fIns_ne k' i0 j
                have hadj_v : (adj v).testBit (g' j) = true := by
                  rw [← hgi0]; exact hadj i0 _ (Ne.symm hne)
                rw [Nat.testBit_and, Bool.and_eq_true]
                exact ⟨hmem _, hadj_v⟩
              · intro a b hab; exact hinj _ _ (fun heq => hab (fIns_inj k' i0 heq))
              · intro a b hab; exact hadj _ _ (fun heq => hab (fIns_inj k' i0 heq))
      · rw [h0] at h; dsimp only at h
        cases k with
        | zero => cases h
        | succ k' =>
          dsimp only at h
          cases hg : greedyTopCover adj k' mask
          · rw [hg] at h; cases h
          · exact greedyTopCover_sound adj hsym k' mask hg
    · rw [hff] at h; dsimp only at h
      cases chunks with
      | nil => cases h
      | cons c cs => exact checkStream_sound_aux adj hsym fuel k mask c cs cur' chunks' h

theorem checkStream_sound (adj : Nat → Nat)
    (hsym : ∀ u w, (adj u).testBit w = (adj w).testBit u)
    (fuel k mask : Nat) (chunks : List Nat)
    (h : checkStreamOk adj fuel k mask chunks = true) :
    NoCliqueMask adj k mask := by
  unfold checkStreamOk at h
  cases hr : checkStream adj fuel k mask 255 chunks with
  | fail => rw [hr] at h; cases h
  | ok cur' chunks' => exact checkStream_sound_aux adj hsym fuel k mask 255 chunks cur' chunks' hr

/-! ### Part 3: Order-6 `S₃` Orbit-Automorphism Reduction (`6 * Q` vertices) -/

def tau6 : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4

def iota6 : Nat → Nat
  | 0 => 2 | 2 => 0 | 1 => 4 | 4 => 1 | 3 => 5 | _ => 3

def s3Tau (u : Nat) : Nat := 6 * (u / 6) + tau6 (u % 6)
def s3Iota (u : Nat) : Nat := 6 * (u / 6) + iota6 (u % 6)

def s3ToRep (r u : Nat) : Nat :=
  match r % 6 with
  | 0 => u
  | 1 => s3Tau u
  | 2 => s3Iota u
  | 3 => s3Iota (s3Tau u)
  | 4 => s3Tau (s3Iota u)
  | _ => s3Tau (s3Iota (s3Tau u))

private theorem tau6_lt (r : Nat) : tau6 r < 6 := by
  unfold tau6; split <;> omega

private theorem iota6_lt (r : Nat) : iota6 r < 6 := by
  unfold iota6; split <;> omega

private theorem s3Tau_div (u : Nat) : s3Tau u / 6 = u / 6 := by
  unfold s3Tau; have := tau6_lt (u % 6); omega

private theorem s3Iota_div (u : Nat) : s3Iota u / 6 = u / 6 := by
  unfold s3Iota; have := iota6_lt (u % 6); omega

private theorem s3Tau_lt {M : Nat} (hM : M % 6 = 0) {u : Nat} (hu : u < M) : s3Tau u < M := by
  have hd := s3Tau_div u; omega

private theorem s3Iota_lt {M : Nat} (hM : M % 6 = 0) {u : Nat} (hu : u < M) : s3Iota u < M := by
  have hd := s3Iota_div u; omega

private theorem s3ToRep_div (r u : Nat) : s3ToRep r u / 6 = u / 6 := by
  unfold s3ToRep; split
  · rfl
  · exact s3Tau_div u
  · exact s3Iota_div u
  · rw [s3Iota_div, s3Tau_div]
  · rw [s3Tau_div, s3Iota_div]
  · rw [s3Tau_div, s3Iota_div, s3Tau_div]

private theorem s3ToRep_lt {M : Nat} (hM : M % 6 = 0) (r : Nat) {u : Nat} (hu : u < M) :
    s3ToRep r u < M := by
  have hd := s3ToRep_div r u; omega

private theorem s3Tau_qr (q r : Nat) (hr : r < 6) : s3Tau (6 * q + r) = 6 * q + tau6 r := by
  unfold s3Tau
  have h1 : (6 * q + r) / 6 = q := by omega
  have h2 : (6 * q + r) % 6 = r := by omega
  rw [h1, h2]

private theorem s3Iota_qr (q r : Nat) (hr : r < 6) : s3Iota (6 * q + r) = 6 * q + iota6 r := by
  unfold s3Iota
  have h1 : (6 * q + r) / 6 = q := by omega
  have h2 : (6 * q + r) % 6 = r := by omega
  rw [h1, h2]

private theorem s3ToRep_self (u : Nat) : s3ToRep (u % 6) u = 6 * (u / 6) := by
  have h : u % 6 < 6 := Nat.mod_lt u (by omega)
  let q := u / 6
  have hu : u = 6 * q + u % 6 := (Nat.div_add_mod u 6).symm
  have hmod : (u % 6) % 6 = u % 6 := Nat.mod_eq_of_lt h
  unfold s3ToRep
  rw [hmod]
  rcases (show u % 6 = 0 ∨ u % 6 = 1 ∨ u % 6 = 2 ∨ u % 6 = 3 ∨ u % 6 = 4 ∨ u % 6 = 5 by omega)
    with hm | hm | hm | hm | hm | hm <;> rw [hm]
  · change u = 6 * (u / 6); omega
  · change s3Tau u = 6 * (u / 6); rw [hu, hm, s3Tau_qr q 1 (by omega)]; simp only [tau6]; omega
  · change s3Iota u = 6 * (u / 6); rw [hu, hm, s3Iota_qr q 2 (by omega)]; simp only [iota6]; omega
  · change s3Iota (s3Tau u) = 6 * (u / 6)
    rw [hu, hm, s3Tau_qr q 3 (by omega), show tau6 3 = 2 from rfl, s3Iota_qr q 2 (by omega)]
    simp only [iota6]; omega
  · change s3Tau (s3Iota u) = 6 * (u / 6)
    rw [hu, hm, s3Iota_qr q 4 (by omega), show iota6 4 = 1 from rfl, s3Tau_qr q 1 (by omega)]
    simp only [tau6]; omega
  · change s3Tau (s3Iota (s3Tau u)) = 6 * (u / 6)
    rw [hu, hm, s3Tau_qr q 5 (by omega), show tau6 5 = 4 from rfl,
        s3Iota_qr q 4 (by omega), show iota6 4 = 1 from rfl, s3Tau_qr q 1 (by omega)]
    simp only [tau6]; omega

private theorem s3Tau_inj {u v : Nat} (h : s3Tau u = s3Tau v) : u = v := by
  have hd : u / 6 = v / 6 := by rw [← s3Tau_div u, ← s3Tau_div v, h]
  unfold s3Tau at h
  have hu : u % 6 < 6 := Nat.mod_lt u (by omega)
  have hv : v % 6 < 6 := Nat.mod_lt v (by omega)
  have ht : tau6 (u % 6) = tau6 (v % 6) := by omega
  have hmod : u % 6 = v % 6 := by
    have : ∀ a b : Fin 6, tau6 a.val = tau6 b.val → a.val = b.val := by decide
    exact this ⟨u % 6, hu⟩ ⟨v % 6, hv⟩ ht
  omega

private theorem s3Iota_inj {u v : Nat} (h : s3Iota u = s3Iota v) : u = v := by
  have hd : u / 6 = v / 6 := by rw [← s3Iota_div u, ← s3Iota_div v, h]
  unfold s3Iota at h
  have hu : u % 6 < 6 := Nat.mod_lt u (by omega)
  have hv : v % 6 < 6 := Nat.mod_lt v (by omega)
  have ht : iota6 (u % 6) = iota6 (v % 6) := by omega
  have hmod : u % 6 = v % 6 := by
    have : ∀ a b : Fin 6, iota6 a.val = iota6 b.val → a.val = b.val := by decide
    exact this ⟨u % 6, hu⟩ ⟨v % 6, hv⟩ ht
  omega

private theorem s3ToRep_inj (r : Nat) {u v : Nat} (h : s3ToRep r u = s3ToRep r v) : u = v := by
  unfold s3ToRep at h; split at h
  · exact h
  · exact s3Tau_inj h
  · exact s3Iota_inj h
  · exact s3Tau_inj (s3Iota_inj h)
  · exact s3Iota_inj (s3Tau_inj h)
  · exact s3Tau_inj (s3Iota_inj (s3Tau_inj h))

def checkAutRowGo (row : Nat → Nat) (f : Nat → Nat) (u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => ((row u).testBit v == (row (f u)).testBit (f v)) && checkAutRowGo row f u v

def checkAutHom (M : Nat) (row : Nat → Nat) (f : Nat → Nat) : Nat → Bool
  | 0 => true
  | u + 1 => checkAutRowGo row f u M && checkAutHom M row f u

private theorem checkAutRowGo_sound (row : Nat → Nat) (f : Nat → Nat) (u : Nat) :
    ∀ m, checkAutRowGo row f u m = true →
      ∀ v < m, (row u).testBit v = (row (f u)).testBit (f v)
  | 0, _, _, hv => by omega
  | m + 1, h, v, hv => by
    simp only [checkAutRowGo, Bool.and_eq_true] at h
    by_cases hvm : v = m
    · subst hvm; exact eq_of_beq h.1
    · exact checkAutRowGo_sound row f u m h.2 v (by omega)

private theorem checkAutHom_sound (M : Nat) (row : Nat → Nat) (f : Nat → Nat) :
    ∀ k, checkAutHom M row f k = true →
      ∀ u < k, ∀ v < M, (row u).testBit v = (row (f u)).testBit (f v)
  | 0, _, _, hu, _, _ => by omega
  | k + 1, h, u, hu, v, hv => by
    simp only [checkAutHom, Bool.and_eq_true] at h
    by_cases huk : u = k
    · subst huk; exact checkAutRowGo_sound row f u M h.1 v hv
    · exact checkAutHom_sound M row f k h.2 u (by omega) v hv

private def findMinOrb : ∀ (n : Nat), (Fin (n + 1) → Nat) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, key =>
    let prev := findMinOrb n (fun i => key ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
    let prev' : Fin (n + 2) := ⟨prev.val, Nat.lt_trans prev.isLt (Nat.lt_succ_self _)⟩
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
    if key last < key prev' then last else prev'

private theorem findMinOrb_le : ∀ (n : Nat) (key : Fin (n + 1) → Nat) (j : Fin (n + 1)),
    key (findMinOrb n key) ≤ key j
  | 0, _, j => by have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hj; exact Nat.le_refl _
  | n + 1, key, j => by
    unfold findMinOrb
    let k' : Fin (n + 1) → Nat := fun i => key ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    let prev := findMinOrb n k'
    let prev' : Fin (n + 2) := ⟨prev.val, Nat.lt_trans prev.isLt (Nat.lt_succ_self _)⟩
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
    have hprev : ∀ i : Fin (n + 1), key prev' ≤ k' i := findMinOrb_le n k'
    dsimp only; split
    · next hlt =>
      if hj : j.val = n + 1 then
        have hjeq : j = last := Fin.ext hj; rw [hjeq]
      else
        have hle := hprev ⟨j.val, by omega⟩
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hle)
    · next hlt =>
      if hj : j.val = n + 1 then
        have hjeq : j = last := Fin.ext hj; rw [hjeq]; dsimp only [last, prev'] at hlt ⊢; omega
      else exact hprev ⟨j.val, by omega⟩

def orbSuffixMask (Q o : Nat) : Nat :=
  ((1 <<< (6 * Q)) - 1) ^^^ ((1 <<< (6 * o)) - 1)

private theorem orbSuffixMask_testBit (Q o x : Nat) (hx1 : 6 * o ≤ x) (hx2 : x < 6 * Q) :
    (orbSuffixMask Q o).testBit x = true := by
  unfold orbSuffixMask
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  have h1 : decide (x < 6 * Q) = true := decide_eq_true hx2
  have h2 : decide (x < 6 * o) = false := decide_eq_false (by omega)
  rw [h1, h2]; rfl

theorem noCliqueMask_of_s3_orbits (Q k : Nat) (row : Nat → Nat)
    (hTau : checkAutHom (6 * Q) row s3Tau (6 * Q) = true)
    (hIota : checkAutHom (6 * Q) row s3Iota (6 * Q) = true)
    (hOrbs : ∀ o : Fin Q, NoCliqueMask row k (row (6 * o.val) &&& orbSuffixMask Q o.val)) :
    NoCliqueMask row (k + 1) ((1 <<< (6 * Q)) - 1) := by
  have hM : (6 * Q) % 6 = 0 := Nat.mul_mod_right 6 Q
  have hTauE := checkAutHom_sound (6 * Q) row s3Tau (6 * Q) hTau
  have hIotaE := checkAutHom_sound (6 * Q) row s3Iota (6 * Q) hIota
  have hActE : ∀ r u v, u < 6 * Q → v < 6 * Q →
      (row u).testBit v = (row (s3ToRep r u)).testBit (s3ToRep r v) := by
    intro r u v hu hv
    unfold s3ToRep
    have hr : r % 6 < 6 := Nat.mod_lt r (by omega)
    match hm : r % 6 with
    | 0 => rfl
    | 1 => exact hTauE u hu v hv
    | 2 => exact hIotaE u hu v hv
    | 3 =>
      rw [hTauE u hu v hv]
      exact hIotaE _ (s3Tau_lt hM hu) _ (s3Tau_lt hM hv)
    | 4 =>
      rw [hIotaE u hu v hv]
      exact hTauE _ (s3Iota_lt hM hu) _ (s3Iota_lt hM hv)
    | 5 =>
      rw [hTauE u hu v hv, hIotaE _ (s3Tau_lt hM hu) _ (s3Tau_lt hM hv)]
      exact hTauE _ (s3Iota_lt hM (s3Tau_lt hM hu)) _ (s3Iota_lt hM (s3Tau_lt hM hv))
    | _ + 6 => omega
  intro g hmem hinj hadj
  have hlt : ∀ i : Fin (k + 1), g i < 6 * Q := by
    intro i
    have hm := hmem i
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hm
    exact hm
  let i0 := findMinOrb k (fun i => g i / 6)
  have hmin : ∀ j : Fin (k + 1), g i0 / 6 ≤ g j / 6 := findMinOrb_le k (fun i => g i / 6)
  let oVal := g i0 / 6
  have hoLt : oVal < Q := by have := hlt i0; omega
  let r := g i0 % 6
  let g' : Fin k → Nat := fun j => s3ToRep r (g (fIns k i0 j))
  refine hOrbs ⟨oVal, hoLt⟩ g' ?_ ?_ ?_
  · intro j
    have hne : fIns k i0 j ≠ i0 := fIns_ne k i0 j
    have hadj0 : (row (g i0)).testBit (g (fIns k i0 j)) = true := hadj i0 _ (Ne.symm hne)
    have hadj1 : (row (6 * oVal)).testBit (g' j) = true := by
      have heq := hActE r (g i0) (g (fIns k i0 j)) (hlt i0) (hlt _)
      rw [s3ToRep_self (g i0)] at heq
      rw [← heq]; exact hadj0
    have hdiv : g' j / 6 = g (fIns k i0 j) / 6 := s3ToRep_div r _
    have hge : 6 * oVal ≤ g' j := by have := hmin (fIns k i0 j); omega
    have hltj : g' j < 6 * Q := s3ToRep_lt hM r (hlt _)
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hadj1, orbSuffixMask_testBit Q oVal (g' j) hge hltj⟩
  · intro a b hab heq
    exact hinj _ _ (fun h => hab (fIns_inj k i0 h)) (s3ToRep_inj r heq)
  · intro a b hab
    have hne : fIns k i0 a ≠ fIns k i0 b := fun h => hab (fIns_inj k i0 h)
    rw [← hActE r (g (fIns k i0 a)) (g (fIns k i0 b)) (hlt _) (hlt _)]
    exact hadj _ _ hne

end LeapsInBounds.Proofs.RamseyTwin
