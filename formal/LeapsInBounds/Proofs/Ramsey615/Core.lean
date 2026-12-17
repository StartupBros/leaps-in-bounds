/-!
# Ramsey615.Core — Pure-Kernel 6×67-Bit Zero-Certificate Clique Checker (`checkAuto6`)

Proves soundness of the zero-certificate greedy-coloring branch-and-bound checker `checkAuto6`
over 6×67-bit block-aligned masks (`M6`), together with vertex-split (`noCliqueMask_branch_eq`)
and involution-orbit peeling (`noCliqueMask_peel_list`) lemmas. Zero Mathlib, zero `sorry`,
zero `native_decide`.
-/

namespace LeapsInBounds.Proofs.Ramsey615

set_option exponentiation.threshold 1024

/-- No `k`-clique exists inside `mask` with respect to bitmask adjacency `adj`. -/
def NoCliqueMask (adj : Nat → Nat) (k mask : Nat) : Prop :=
  ∀ f : Fin k → Nat,
    (∀ i : Fin k, mask.testBit (f i) = true) →
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) →
    (∀ i j : Fin k, i ≠ j → (adj (f i)).testBit (f j) = true) →
    False

/-! ### Finite-Index Skip Helper -/

def fSkip (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if h : i.val < pivot.val then ⟨i.val, Nat.lt_trans h pivot.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem fSkip_ne (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : fSkip m pivot i ≠ pivot := by
  unfold fSkip; split
  · intro heq; have hv : i.val = pivot.val := congrArg Fin.val heq; omega
  · intro heq; have hv : i.val + 1 = pivot.val := congrArg Fin.val heq; omega

theorem fSkip_inj (m : Nat) (pivot : Fin (m + 1)) {i j : Fin m}
    (h : fSkip m pivot i = fSkip m pivot j) : i = j := by
  unfold fSkip at h; split at h <;> split at h
  · exact Fin.ext (Fin.mk.inj h)
  · have hv : i.val = j.val + 1 := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

/-! ### Bitwise Helper Lemmas -/

theorem testBit_one_shl (k v : Nat) : (Nat.shiftLeft 1 k).testBit v = decide (v = k) := by
  change (1 <<< k).testBit v = decide (v = k)
  rw [Nat.testBit_shiftLeft]
  by_cases h : v ≥ k
  · by_cases hvk : v = k
    · subst hvk; simp
    · have hne : v - k ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp only [h, decide_true, Bool.true_and, hvk, decide_false, hm]
      simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
      have hle : 1 / 2 ^ m ≤ 1 := Nat.div_le_self 1 (2 ^ m)
      have hdiv : (1 / 2 ^ m) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  · have hne : v ≠ k := by omega
    simp [h, hne]

theorem testBit_clearBit (mask v x : Nat) (hv : mask.testBit v = true) :
    (mask ^^^ Nat.shiftLeft 1 v).testBit x = (mask.testBit x && decide (x ≠ v)) := by
  rw [Nat.testBit_xor, testBit_one_shl]
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · simp [hxv]

theorem clearBit_lt_two_pow (n mask v : Nat) (hm : mask < 2 ^ n) (hv : mask.testBit v = true) :
    mask ^^^ Nat.shiftLeft 1 v < 2 ^ n := by
  have hvlt : v < n := by
    exact Decidable.byContradiction fun hge => by
      have h1 : 2 ^ n ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : mask < 2 ^ v := Nat.lt_of_lt_of_le hm h1
      rw [Nat.testBit_lt_two_pow hlt] at hv
      cases hv
  have hsh : Nat.shiftLeft 1 v < 2 ^ n := by
    change 1 <<< v < 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) hvlt
  exact Nat.xor_lt_two_pow hm hsh

/-! ### 6×67-Bit Block-Aligned Bitmasks (`M6`) & Fast 67-Bit `fl67` -/

/-- Six 67-bit words representing a 402-bit vertex subset (`v = 67*blk + b`). -/
structure M6 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

def mask67 : Nat := 0x7ffffffffffffffff

theorem mask67_eq : mask67 = 2 ^ 67 - 1 := by rfl

theorem mask67_lt : mask67 < 2 ^ 67 := by decide

theorem mask67_testBit (k : Nat) : mask67.testBit k = decide (k < 67) := by
  rw [mask67_eq]; exact Nat.testBit_two_pow_sub_one 67 k

@[inline] def forceN {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn n (f 0) (fun n' => f (Nat.succ n'))

theorem forceN_eq {α : Type} (n : Nat) (f : Nat → α) : forceN n f = f n := by
  cases n <;> rfl

def M6.ofNat (n : Nat) : M6 :=
  ⟨Nat.land n mask67,
   Nat.land (Nat.shiftRight n 67) mask67,
   Nat.land (Nat.shiftRight n 134) mask67,
   Nat.land (Nat.shiftRight n 201) mask67,
   Nat.land (Nat.shiftRight n 268) mask67,
   Nat.land (Nat.shiftRight n 335) mask67⟩

def M6.toNat (m : M6) : Nat :=
  m.b0 ||| (m.b1 <<< 67) ||| (m.b2 <<< 134) ||| (m.b3 <<< 201) ||| (m.b4 <<< 268) ||| (m.b5 <<< 335)

def M6.testBit (m : M6) (v : Nat) : Bool :=
  match v / 67 with
  | 0 => m.b0.testBit (v % 67)
  | 1 => m.b1.testBit (v % 67)
  | 2 => m.b2.testBit (v % 67)
  | 3 => m.b3.testBit (v % 67)
  | 4 => m.b4.testBit (v % 67)
  | 5 => m.b5.testBit (v % 67)
  | _ => false

def M6.bounded (m : M6) : Prop :=
  m.b0 < 2 ^ 67 ∧ m.b1 < 2 ^ 67 ∧ m.b2 < 2 ^ 67 ∧ m.b3 < 2 ^ 67 ∧ m.b4 < 2 ^ 67 ∧ m.b5 < 2 ^ 67

def M6.land (a b : M6) : M6 :=
  ⟨Nat.land a.b0 b.b0, Nat.land a.b1 b.b1, Nat.land a.b2 b.b2,
   Nat.land a.b3 b.b3, Nat.land a.b4 b.b4, Nat.land a.b5 b.b5⟩

def M6.isZero (a : M6) : Bool :=
  M6.casesOn a fun b0 b1 b2 b3 b4 b5 =>
    Nat.casesOn b5 (Nat.casesOn b4 (Nat.casesOn b3 (Nat.casesOn b2
      (Nat.casesOn b1 (Nat.casesOn b0 true fun _ => false)
        fun _ => false) fun _ => false) fun _ => false) fun _ => false) fun _ => false

def M6.force {α : Type} (m : M6) (f : M6 → α) : α :=
  M6.casesOn m fun b0 b1 b2 b3 b4 b5 =>
    forceN b0 fun v0 => forceN b1 fun v1 => forceN b2 fun v2 =>
    forceN b3 fun v3 => forceN b4 fun v4 => forceN b5 fun v5 =>
      f ⟨v0, v1, v2, v3, v4, v5⟩

theorem M6.force_eq {α : Type} (m : M6) (f : M6 → α) : M6.force m f = f m := by
  cases m with
  | mk b0 b1 b2 b3 b4 b5 =>
    simp only [M6.force, forceN_eq]

theorem M6.ofNat_bounded (n : Nat) : (M6.ofNat n).bounded := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.lt_of_le_of_lt Nat.and_le_right mask67_lt

theorem M6.ofNat_testBit (n v : Nat) :
    (M6.ofNat n).testBit v = if v < 402 then n.testBit v else false := by
  unfold M6.testBit M6.ofNat
  have hmlt : v % 67 < 67 := Nat.mod_lt v (by omega)
  if h0 : v / 67 = 0 then
    have hv : v < 402 := by omega
    have hv67 : v < 67 := by omega
    have hveq : v % 67 = v := by omega
    rw [h0]; simp only [hv, ite_true]
    change (n &&& mask67).testBit (v % 67) = n.testBit v
    rw [Nat.testBit_and, mask67_testBit, hveq]; simp [hv67]
  else if h1 : v / 67 = 1 then
    have hv : v < 402 := by omega
    rw [h1]; simp only [hv, ite_true]
    change ((n >>> 67) &&& mask67).testBit (v % 67) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask67_testBit]
    simp [hmlt, show 67 + v % 67 = v by omega]
  else if h2 : v / 67 = 2 then
    have hv : v < 402 := by omega
    rw [h2]; simp only [hv, ite_true]
    change ((n >>> 134) &&& mask67).testBit (v % 67) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask67_testBit]
    simp [hmlt, show 134 + v % 67 = v by omega]
  else if h3 : v / 67 = 3 then
    have hv : v < 402 := by omega
    rw [h3]; simp only [hv, ite_true]
    change ((n >>> 201) &&& mask67).testBit (v % 67) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask67_testBit]
    simp [hmlt, show 201 + v % 67 = v by omega]
  else if h4 : v / 67 = 4 then
    have hv : v < 402 := by omega
    rw [h4]; simp only [hv, ite_true]
    change ((n >>> 268) &&& mask67).testBit (v % 67) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask67_testBit]
    simp [hmlt, show 268 + v % 67 = v by omega]
  else if h5 : v / 67 = 5 then
    have hv : v < 402 := by omega
    rw [h5]; simp only [hv, ite_true]
    change ((n >>> 335) &&& mask67).testBit (v % 67) = n.testBit v
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mask67_testBit]
    simp [hmlt, show 335 + v % 67 = v by omega]
  else
    have hv : ¬ (v < 402) := by omega
    simp only [hv, ite_false]

theorem M6.toNat_testBit (m : M6) (hm : m.bounded) (v : Nat) :
    m.toNat.testBit v = m.testBit v := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5⟩
  have hsh : ∀ (w s : Nat), w < 2 ^ 67 →
      (w <<< s).testBit v = if s ≤ v ∧ v < s + 67 then w.testBit (v - s) else false := by
    intro w s hw
    rw [Nat.testBit_shiftLeft]
    if hge : v ≥ s then
      if hlt : v - s < 67 then
        have hc : s ≤ v ∧ v < s + 67 := by omega
        simp [hge, hc]
      else
        have hc : ¬ (s ≤ v ∧ v < s + 67) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        simp only [hge, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
    else
      have hc : ¬ (s ≤ v ∧ v < s + 67) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      simp [hge]
  unfold M6.toNat M6.testBit
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  have hb0 : m.b0.testBit v = if 0 ≤ v ∧ v < 67 then m.b0.testBit v else false := by
    if h : v < 67 then simp [h]
    else
      simp only [show ¬ (0 ≤ v ∧ v < 67) by omega, ite_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hb0, hsh m.b1 67 h1, hsh m.b2 134 h2, hsh m.b3 201 h3, hsh m.b4 268 h4, hsh m.b5 335 h5]
  if c0 : v < 67 then
    rw [show v / 67 = 0 by omega, show v % 67 = v by omega]
    simp [c0, show ¬ (67 ≤ v) by omega, show ¬ (134 ≤ v) by omega, show ¬ (201 ≤ v) by omega,
          show ¬ (268 ≤ v) by omega, show ¬ (335 ≤ v) by omega]
  else if c1 : v < 134 then
    rw [show v / 67 = 1 by omega, show v % 67 = v - 67 by omega]
    simp [c0, c1, show 67 ≤ v by omega, show ¬ (134 ≤ v) by omega, show ¬ (201 ≤ v) by omega,
          show ¬ (268 ≤ v) by omega, show ¬ (335 ≤ v) by omega]
  else if c2 : v < 201 then
    rw [show v / 67 = 2 by omega, show v % 67 = v - 134 by omega]
    simp [c0, c1, c2, show 134 ≤ v by omega, show ¬ (201 ≤ v) by omega,
          show ¬ (268 ≤ v) by omega, show ¬ (335 ≤ v) by omega]
  else if c3 : v < 268 then
    rw [show v / 67 = 3 by omega, show v % 67 = v - 201 by omega]
    simp [c0, c1, c2, c3, show 201 ≤ v by omega, show ¬ (268 ≤ v) by omega, show ¬ (335 ≤ v) by omega]
  else if c4 : v < 335 then
    rw [show v / 67 = 4 by omega, show v % 67 = v - 268 by omega]
    simp [c0, c1, c2, c3, c4, show 268 ≤ v by omega, show ¬ (335 ≤ v) by omega]
  else if c5 : v < 402 then
    rw [show v / 67 = 5 by omega, show v % 67 = v - 335 by omega]
    simp [c0, c1, c2, c3, c4, c5, show 335 ≤ v by omega]
  else
    have hge : 6 ≤ v / 67 := by omega
    simp only [c0, c1, c2, c3, c4, c5, and_false, ite_false, Bool.or_false]
    split <;> first | rfl | omega

theorem M6.testBit_lt402 (m : M6) (v : Nat) (h : m.testBit v = true) : v < 402 := by
  unfold M6.testBit at h
  split at h <;> first | omega | cases h

theorem M6.land_testBit (a b : M6) (v : Nat) :
    (M6.land a b).testBit v = (a.testBit v && b.testBit v) := by
  unfold M6.testBit M6.land
  split <;> first | exact Nat.testBit_and _ _ _ | rfl

theorem M6.land_bounded_left (a b : M6) (ha : a.bounded) : (M6.land a b).bounded := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5⟩
  exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left h0, Nat.lt_of_le_of_lt Nat.and_le_left h1,
         Nat.lt_of_le_of_lt Nat.and_le_left h2, Nat.lt_of_le_of_lt Nat.and_le_left h3,
         Nat.lt_of_le_of_lt Nat.and_le_left h4, Nat.lt_of_le_of_lt Nat.and_le_left h5⟩

theorem M6.isZero_iff (m : M6) :
    m.isZero = true ↔ (m.b0 = 0 ∧ m.b1 = 0 ∧ m.b2 = 0 ∧ m.b3 = 0 ∧ m.b4 = 0 ∧ m.b5 = 0) := by
  cases m with
  | mk b0 b1 b2 b3 b4 b5 =>
    unfold M6.isZero
    cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;>
      first
      | exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
      | exact ⟨fun h => (by cases h), fun ⟨h0, h1, h2, h3, h4, h5⟩ => by dsimp only at h0 h1 h2 h3 h4 h5; omega⟩

theorem M6.isZero_testBit (m : M6) (h : m.isZero = true) (v : Nat) : m.testBit v = false := by
  rcases (M6.isZero_iff m).mp h with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold M6.testBit
  split <;> simp [h0, h1, h2, h3, h4, h5, Nat.zero_testBit]

/-- No `k`-clique exists inside `m : M6` with respect to block-indexed adjacency `adj6`. -/
def NoCliqueM6 (adj6 : Nat → Nat → M6) (k : Nat) (m : M6) : Prop :=
  ∀ f : Fin k → Nat,
    (∀ i : Fin k, m.testBit (f i) = true) →
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) →
    (∀ i j : Fin k, i ≠ j → (adj6 (f i / 67) (f i % 67)).testBit (f j) = true) →
    False

/-! ### Fast 67-Bit `fl67` (Pure `Nat.casesOn`, Zero `HAdd`) -/

def fl4 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 2)
    (Nat.casesOn (Nat.shiftRight m 1) 0 (fun _ => 1))
    (fun q => Nat.casesOn (Nat.shiftRight (Nat.succ q) 1) 2 (fun _ => 3))

def fl8 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 4) (fl4 m) (fun q => Nat.add 4 (fl4 (Nat.succ q)))

def fl16 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 8) (fl8 m) (fun q => Nat.add 8 (fl8 (Nat.succ q)))

def fl32 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 16) (fl16 m) (fun q => Nat.add 16 (fl16 (Nat.succ q)))

def fl64 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 32) (fl32 m) (fun q => Nat.add 32 (fl32 (Nat.succ q)))

def fl67 (m : Nat) : Nat :=
  Nat.casesOn (Nat.shiftRight m 64) (fl64 m) (fun q => Nat.add 64 (fl4 (Nat.succ q)))

private theorem fl4_spec : ∀ m : Fin 16, 0 < m.val → m.val.testBit (fl4 m.val) = true ∧ fl4 m.val < 4 := by
  decide

private theorem fl_step (w1 w2 : Nat) (f1 f2 : Nat → Nat)
    (hf1 : ∀ x, 0 < x → x < 2 ^ w1 → x.testBit (f1 x) = true ∧ f1 x < w1)
    (hf2 : ∀ x, 0 < x → x < 2 ^ w2 → x.testBit (f2 x) = true ∧ f2 x < w2)
    (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ (w1 + w2)) :
    let r := Nat.casesOn (Nat.shiftRight m w1) (f1 m) (fun q => Nat.add w1 (f2 (Nat.succ q)))
    m.testBit r = true ∧ r < w1 + w2 := by
  dsimp only
  have hdiv : Nat.shiftRight m w1 = m / 2 ^ w1 := Nat.shiftRight_eq_div_pow m w1
  cases hq : Nat.shiftRight m w1 with
  | zero =>
    have hlt : m < 2 ^ w1 := by
      have h0 : m / 2 ^ w1 = 0 := by rw [← hdiv, hq]
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w1)).mp h0
    have ⟨htb, hfl⟩ := hf1 m hm0 hlt
    exact ⟨htb, Nat.lt_of_lt_of_le hfl (Nat.le_add_right w1 w2)⟩
  | succ q =>
    have hq_eq : q + 1 = m / 2 ^ w1 := by rw [← hdiv, hq]
    have hq_lt : q + 1 < 2 ^ w2 := by
      rw [hq_eq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w1)]
      rw [Nat.mul_comm, ← Nat.pow_add]
      exact hm
    have ⟨htb, hfl⟩ := hf2 (q + 1) (Nat.succ_pos q) hq_lt
    have hshift : (Nat.shiftRight m w1).testBit (f2 (q + 1)) = m.testBit (w1 + f2 (q + 1)) := by
      change (m >>> w1).testBit _ = _; rw [Nat.testBit_shiftRight]
    change m.testBit (w1 + f2 (q + 1)) = true ∧ w1 + f2 (q + 1) < w1 + w2
    rw [← hshift, hq]
    exact ⟨htb, Nat.add_lt_add_left hfl w1⟩

theorem fl67_spec (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ 67) :
    m.testBit (fl67 m) = true ∧ fl67 m < 67 := by
  have h4 : ∀ x, 0 < x → x < 2 ^ 4 → x.testBit (fl4 x) = true ∧ fl4 x < 4 :=
    fun x hx0 hx => fl4_spec ⟨x, hx⟩ hx0
  have h8 : ∀ x, 0 < x → x < 2 ^ 8 → x.testBit (fl8 x) = true ∧ fl8 x < 8 :=
    fun x hx0 hx => fl_step 4 4 fl4 fl4 h4 h4 x hx0 hx
  have h16 : ∀ x, 0 < x → x < 2 ^ 16 → x.testBit (fl16 x) = true ∧ fl16 x < 16 :=
    fun x hx0 hx => fl_step 8 8 fl8 fl8 h8 h8 x hx0 hx
  have h32 : ∀ x, 0 < x → x < 2 ^ 32 → x.testBit (fl32 x) = true ∧ fl32 x < 32 :=
    fun x hx0 hx => fl_step 16 16 fl16 fl16 h16 h16 x hx0 hx
  have h64 : ∀ x, 0 < x → x < 2 ^ 64 → x.testBit (fl64 x) = true ∧ fl64 x < 64 :=
    fun x hx0 hx => fl_step 32 32 fl32 fl32 h32 h32 x hx0 hx
  have h3 : ∀ x, 0 < x → x < 2 ^ 3 → x.testBit (fl4 x) = true ∧ fl4 x < 3 := by
    intro x hx0 hx
    have : ∀ y : Fin 8, 0 < y.val → y.val.testBit (fl4 y.val) = true ∧ fl4 y.val < 3 := by decide
    exact this ⟨x, hx⟩ hx0
  exact fl_step 64 3 fl64 fl4 h64 h3 m hm0 hm

/-! ### Zero-Certificate Pure-Kernel Checker `checkAuto6` Over `M6` -/

/-- Peel one independent set out of `r` using block-indexed non-adjacency `nonAdj`. -/
def peel6 (nonAdj : Nat → Nat → M6) : Nat → M6 → M6 → M6
  | 0, _, r => r
  | fuel + 1, a, r =>
    M6.casesOn a fun a0 a1 a2 a3 a4 a5 =>
    M6.casesOn r fun r0 r1 r2 r3 r4 r5 =>
      Nat.casesOn a5
        (Nat.casesOn a4
          (Nat.casesOn a3
            (Nat.casesOn a2
              (Nat.casesOn a1
                (Nat.casesOn a0 ⟨r0, r1, r2, r3, r4, r5⟩ fun w' =>
                  forceN (fl67 (Nat.succ w')) fun b =>
                    M6.casesOn (nonAdj 0 b) fun n0 _ _ _ _ _ =>
                      peel6 nonAdj fuel ⟨Nat.land (Nat.succ w') n0, 0, 0, 0, 0, 0⟩
                        ⟨Nat.xor r0 (Nat.shiftLeft 1 b), r1, r2, r3, r4, r5⟩)
                fun w' =>
                  forceN (fl67 (Nat.succ w')) fun b =>
                    M6.casesOn (nonAdj 1 b) fun n0 n1 _ _ _ _ =>
                      peel6 nonAdj fuel ⟨Nat.land a0 n0, Nat.land (Nat.succ w') n1, 0, 0, 0, 0⟩
                        ⟨r0, Nat.xor r1 (Nat.shiftLeft 1 b), r2, r3, r4, r5⟩)
              fun w' =>
                forceN (fl67 (Nat.succ w')) fun b =>
                  M6.casesOn (nonAdj 2 b) fun n0 n1 n2 _ _ _ =>
                    peel6 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land (Nat.succ w') n2, 0, 0, 0⟩
                      ⟨r0, r1, Nat.xor r2 (Nat.shiftLeft 1 b), r3, r4, r5⟩)
            fun w' =>
              forceN (fl67 (Nat.succ w')) fun b =>
                M6.casesOn (nonAdj 3 b) fun n0 n1 n2 n3 _ _ =>
                  peel6 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land (Nat.succ w') n3, 0, 0⟩
                    ⟨r0, r1, r2, Nat.xor r3 (Nat.shiftLeft 1 b), r4, r5⟩)
          fun w' =>
            forceN (fl67 (Nat.succ w')) fun b =>
              M6.casesOn (nonAdj 4 b) fun n0 n1 n2 n3 n4 _ =>
                peel6 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land (Nat.succ w') n4, 0⟩
                  ⟨r0, r1, r2, r3, Nat.xor r4 (Nat.shiftLeft 1 b), r5⟩)
        fun w' =>
          forceN (fl67 (Nat.succ w')) fun b =>
            M6.casesOn (nonAdj 5 b) fun n0 n1 n2 n3 n4 n5 =>
              peel6 nonAdj fuel ⟨Nat.land a0 n0, Nat.land a1 n1, Nat.land a2 n2, Nat.land a3 n3, Nat.land a4 n4, Nat.land (Nat.succ w') n5⟩
                ⟨r0, r1, r2, r3, r4, Nat.xor r5 (Nat.shiftLeft 1 b)⟩

/-- Peel up to `c` independent sets from `rem`. -/
def greedy6 (nonAdj : Nat → Nat → M6) : Nat → M6 → M6
  | 0, rem => rem
  | c + 1, rem =>
    M6.force (peel6 nonAdj 32 rem rem) fun r2 =>
      Bool.casesOn r2.isZero (greedy6 nonAdj c r2) ⟨0, 0, 0, 0, 0, 0⟩

/-- Branch over every vertex remaining in `rem`, removing it from `m` and checking `sub` on its neighborhood. -/
def branchLoop (adj : Nat → Nat → M6) (sub : M6 → Bool) : Nat → M6 → M6 → Bool
  | 0, _, rem => rem.isZero
  | n + 1, m, rem =>
    M6.force m fun mf =>
    M6.force rem fun rf =>
    M6.casesOn rf fun g0 g1 g2 g3 g4 g5 =>
    M6.casesOn mf fun m0 m1 m2 m3 m4 m5 =>
      Nat.casesOn g5
        (Nat.casesOn g4
          (Nat.casesOn g3
            (Nat.casesOn g2
              (Nat.casesOn g1
                (Nat.casesOn g0 true fun w' =>
                  forceN (fl67 (Nat.succ w')) fun b =>
                    let bit := Nat.shiftLeft 1 b
                    let m' : M6 := ⟨Nat.xor m0 bit, m1, m2, m3, m4, m5⟩
                    Bool.casesOn (sub (M6.land m' (adj 0 b))) false
                      (branchLoop adj sub n m' ⟨Nat.xor (Nat.succ w') bit, 0, 0, 0, 0, 0⟩))
                fun w' =>
                  forceN (fl67 (Nat.succ w')) fun b =>
                    let bit := Nat.shiftLeft 1 b
                    let m' : M6 := ⟨m0, Nat.xor m1 bit, m2, m3, m4, m5⟩
                    Bool.casesOn (sub (M6.land m' (adj 1 b))) false
                      (branchLoop adj sub n m' ⟨g0, Nat.xor (Nat.succ w') bit, 0, 0, 0, 0⟩))
              fun w' =>
                forceN (fl67 (Nat.succ w')) fun b =>
                  let bit := Nat.shiftLeft 1 b
                  let m' : M6 := ⟨m0, m1, Nat.xor m2 bit, m3, m4, m5⟩
                  Bool.casesOn (sub (M6.land m' (adj 2 b))) false
                    (branchLoop adj sub n m' ⟨g0, g1, Nat.xor (Nat.succ w') bit, 0, 0, 0⟩))
            fun w' =>
              forceN (fl67 (Nat.succ w')) fun b =>
                let bit := Nat.shiftLeft 1 b
                let m' : M6 := ⟨m0, m1, m2, Nat.xor m3 bit, m4, m5⟩
                Bool.casesOn (sub (M6.land m' (adj 3 b))) false
                  (branchLoop adj sub n m' ⟨g0, g1, g2, Nat.xor (Nat.succ w') bit, 0, 0⟩))
          fun w' =>
            forceN (fl67 (Nat.succ w')) fun b =>
              let bit := Nat.shiftLeft 1 b
              let m' : M6 := ⟨m0, m1, m2, m3, Nat.xor m4 bit, m5⟩
              Bool.casesOn (sub (M6.land m' (adj 4 b))) false
                (branchLoop adj sub n m' ⟨g0, g1, g2, g3, Nat.xor (Nat.succ w') bit, 0⟩))
        fun w' =>
          forceN (fl67 (Nat.succ w')) fun b =>
            let bit := Nat.shiftLeft 1 b
            let m' : M6 := ⟨m0, m1, m2, m3, m4, Nat.xor m5 bit⟩
            Bool.casesOn (sub (M6.land m' (adj 5 b))) false
              (branchLoop adj sub n m' ⟨g0, g1, g2, g3, g4, Nat.xor (Nat.succ w') bit⟩)

/-- Zero-certificate pure-kernel Tomita color-class checker proving `NoCliqueM6 adj6 k m`. -/
def checkAuto6 (adj nonAdj : Nat → Nat → M6) : Nat → M6 → Bool
  | 0, _ => false
  | 1, m => m.isZero
  | k'' + 2, m =>
    M6.force m fun mf =>
      Bool.casesOn mf.isZero
        (branchLoop adj (checkAuto6 adj nonAdj (Nat.succ k'')) 402 mf
          (greedy6 nonAdj (Nat.succ k'') mf))
        true

/-! ### Soundness Proofs for `peel6`, `greedy6`, and `checkAuto6` -/

private def M6.clearAt (m : M6) (blk b : Nat) : M6 :=
  match blk with
  | 0 => ⟨Nat.xor m.b0 (Nat.shiftLeft 1 b), m.b1, m.b2, m.b3, m.b4, m.b5⟩
  | 1 => ⟨m.b0, Nat.xor m.b1 (Nat.shiftLeft 1 b), m.b2, m.b3, m.b4, m.b5⟩
  | 2 => ⟨m.b0, m.b1, Nat.xor m.b2 (Nat.shiftLeft 1 b), m.b3, m.b4, m.b5⟩
  | 3 => ⟨m.b0, m.b1, m.b2, Nat.xor m.b3 (Nat.shiftLeft 1 b), m.b4, m.b5⟩
  | 4 => ⟨m.b0, m.b1, m.b2, m.b3, Nat.xor m.b4 (Nat.shiftLeft 1 b), m.b5⟩
  | _ => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, Nat.xor m.b5 (Nat.shiftLeft 1 b)⟩

private theorem M6.clearAt_bounded (m : M6) (blk b : Nat) (hm : m.bounded)
    (hblk : blk < 6) (hv : m.testBit (67 * blk + b) = true) (hb : b < 67) :
    (m.clearAt blk b).bounded := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold M6.testBit at hv
  have hd : (67 * blk + b) / 67 = blk := by omega
  have hr : (67 * blk + b) % 67 = b := by omega
  rw [hd, hr] at hv
  match blk with
  | 0 => exact ⟨clearBit_lt_two_pow 67 _ _ h0 hv, h1, h2, h3, h4, h5⟩
  | 1 => exact ⟨h0, clearBit_lt_two_pow 67 _ _ h1 hv, h2, h3, h4, h5⟩
  | 2 => exact ⟨h0, h1, clearBit_lt_two_pow 67 _ _ h2 hv, h3, h4, h5⟩
  | 3 => exact ⟨h0, h1, h2, clearBit_lt_two_pow 67 _ _ h3 hv, h4, h5⟩
  | 4 => exact ⟨h0, h1, h2, h3, clearBit_lt_two_pow 67 _ _ h4 hv, h5⟩
  | 5 => exact ⟨h0, h1, h2, h3, h4, clearBit_lt_two_pow 67 _ _ h5 hv⟩
  | _ + 6 => omega

private theorem M6.clearAt_testBit (m : M6) (blk b x : Nat)
    (hblk : blk < 6) (hb : b < 67) (hv : m.testBit (67 * blk + b) = true) :
    (m.clearAt blk b).testBit x = (m.testBit x && decide (x ≠ 67 * blk + b)) := by
  unfold M6.testBit at hv ⊢
  have hd : (67 * blk + b) / 67 = blk := by omega
  have hr : (67 * blk + b) % 67 = b := by omega
  rw [hd, hr] at hv
  if hxblk : x / 67 = blk then
    have hiff : x ≠ 67 * blk + b ↔ x % 67 ≠ b := by omega
    have hdec : decide (x ≠ 67 * blk + b) = decide (x % 67 ≠ b) := by
      by_cases h : x % 67 ≠ b
      · simp [h, hiff.mpr h]
      · simp [h, show ¬ (x ≠ 67 * blk + b) from fun hc => h (hiff.mp hc)]
    rw [hxblk, hdec]
    match blk with
    | 0 => exact testBit_clearBit m.b0 b (x % 67) hv
    | 1 => exact testBit_clearBit m.b1 b (x % 67) hv
    | 2 => exact testBit_clearBit m.b2 b (x % 67) hv
    | 3 => exact testBit_clearBit m.b3 b (x % 67) hv
    | 4 => exact testBit_clearBit m.b4 b (x % 67) hv
    | 5 => exact testBit_clearBit m.b5 b (x % 67) hv
    | _ + 6 => omega
  else
    have hne : x ≠ 67 * blk + b := by omega
    rw [decide_eq_true hne, Bool.and_true]
    match blk with
    | 0 => unfold M6.clearAt; split <;> first | rfl | omega
    | 1 => unfold M6.clearAt; split <;> first | rfl | omega
    | 2 => unfold M6.clearAt; split <;> first | rfl | omega
    | 3 => unfold M6.clearAt; split <;> first | rfl | omega
    | 4 => unfold M6.clearAt; split <;> first | rfl | omega
    | 5 => unfold M6.clearAt; split <;> first | rfl | omega
    | _ + 6 => omega

private theorem peel6_step_spec (adj6 nonAdj6 : Nat → Nat → M6)
    (hnon : ∀ a b w, a < 6 → b < 67 → (nonAdj6 a b).testBit w = true →
      67 * a + b ≠ w ∧ (adj6 a b).testBit w = false)
    (hsym : ∀ u w, u < 402 → w < 402 →
      (adj6 (u / 67) (u % 67)).testBit w = (adj6 (w / 67) (w % 67)).testBit u)
    (fuel : Nat) (a r : M6) (blk b : Nat)
    (ha_bd : a.bounded) (hr_bd : r.bounded)
    (hsub : ∀ x, a.testBit x = true → r.testBit x = true)
    (hblk : blk < 6) (hb : b < 67) (hv_av : a.testBit (67 * blk + b) = true)
    (ih : ∀ a' r', a'.bounded → r'.bounded → (∀ x, a'.testBit x = true → r'.testBit x = true) →
      let r2 := peel6 nonAdj6 fuel a' r'
      r2.bounded ∧
      (∀ x, r2.testBit x = true → r'.testBit x = true) ∧
      (∀ x, r'.testBit x = true → r2.testBit x = false → a'.testBit x = true) ∧
      (∀ u w, u ≠ w → r'.testBit u = true → r2.testBit u = false →
        r'.testBit w = true → r2.testBit w = false → (adj6 (u / 67) (u % 67)).testBit w = false)) :
    let a1 := M6.land a (nonAdj6 blk b)
    let r1 := r.clearAt blk b
    let res := peel6 nonAdj6 fuel a1 r1
    res.bounded ∧
    (∀ x, res.testBit x = true → r.testBit x = true) ∧
    (∀ x, r.testBit x = true → res.testBit x = false → a.testBit x = true) ∧
    (∀ u w, u ≠ w → r.testBit u = true → res.testBit u = false →
      r.testBit w = true → res.testBit w = false → (adj6 (u / 67) (u % 67)).testBit w = false) := by
  intro a1 r1 res
  let v := 67 * blk + b
  have hv_r : r.testBit v = true := hsub v hv_av
  have hr1_bd : r1.bounded := M6.clearAt_bounded r blk b hr_bd hblk hv_r hb
  have ha1_bd : a1.bounded := M6.land_bounded_left a (nonAdj6 blk b) ha_bd
  have hr1_tb : ∀ x, r1.testBit x = (r.testBit x && decide (x ≠ v)) :=
    fun x => M6.clearAt_testBit r blk b x hblk hb hv_r
  have ha1_sub : ∀ x, a1.testBit x = true → r1.testBit x = true := by
    intro x hx
    rw [M6.land_testBit, Bool.and_eq_true] at hx
    rw [hr1_tb, Bool.and_eq_true]
    exact ⟨hsub x hx.1, decide_eq_true (hnon blk b x hblk hb hx.2).1.symm⟩
  obtain ⟨hbd', hsub', hin', hind'⟩ := ih a1 r1 ha1_bd hr1_bd ha1_sub
  refine ⟨hbd', ?_, ?_, ?_⟩
  · intro x hx
    have h1 := hsub' x hx; rw [hr1_tb] at h1
    exact (Bool.and_eq_true _ _ |>.mp h1).1
  · intro x hrx hnx
    by_cases hxv : x = v
    · subst hxv; exact hv_av
    · have hr1x : r1.testBit x = true := by rw [hr1_tb]; simp [hrx, hxv]
      have ha1x := hin' x hr1x hnx
      rw [M6.land_testBit, Bool.and_eq_true] at ha1x
      exact ha1x.1
  · intro u w huw hru hnu hrw hnw
    have hvd : v / 67 = blk := by omega
    have hvr : v % 67 = b := by omega
    by_cases huv : u = v
    · subst huv
      have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, Ne.symm huw]
      have ha1w := hin' w hr1w hnw
      rw [M6.land_testBit, Bool.and_eq_true] at ha1w
      rw [hvd, hvr]
      exact (hnon blk b w hblk hb ha1w.2).2
    · by_cases hwv : w = v
      · subst hwv
        have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have ha1u := hin' u hr1u hnu
        rw [M6.land_testBit, Bool.and_eq_true] at ha1u
        rw [hsym u v (M6.testBit_lt402 r u hru) (by omega), hvd, hvr]
        exact (hnon blk b u hblk hb ha1u.2).2
      · have hr1u : r1.testBit u = true := by rw [hr1_tb]; simp [hru, huv]
        have hr1w : r1.testBit w = true := by rw [hr1_tb]; simp [hrw, hwv]
        exact hind' u w huw hr1u hnu hr1w hnw

theorem peel6_sound (adj6 nonAdj6 : Nat → Nat → M6)
    (hnon : ∀ a b w, a < 6 → b < 67 → (nonAdj6 a b).testBit w = true →
      67 * a + b ≠ w ∧ (adj6 a b).testBit w = false)
    (hsym : ∀ u w, u < 402 → w < 402 →
      (adj6 (u / 67) (u % 67)).testBit w = (adj6 (w / 67) (w % 67)).testBit u) :
    ∀ (fuel : Nat) (a r : M6),
      a.bounded → r.bounded →
      (∀ x, a.testBit x = true → r.testBit x = true) →
      let r' := peel6 nonAdj6 fuel a r
      r'.bounded ∧
      (∀ x, r'.testBit x = true → r.testBit x = true) ∧
      (∀ x, r.testBit x = true → r'.testBit x = false → a.testBit x = true) ∧
      (∀ u w, u ≠ w → r.testBit u = true → r'.testBit u = false →
        r.testBit w = true → r'.testBit w = false → (adj6 (u / 67) (u % 67)).testBit w = false)
  | 0, _, r, _, hr_bd, _ =>
    ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by simp only [peel6] at h2; rw [h1] at h2; cases h2),
      fun _ _ _ h1 h2 _ _ => (by simp only [peel6] at h2; rw [h1] at h2; cases h2)⟩
  | fuel + 1, ⟨a0, a1, a2, a3, a4, a5⟩, ⟨r0, r1, r2, r3, r4, r5⟩, ha_bd, hr_bd, hsub => by
    have ih := peel6_sound adj6 nonAdj6 hnon hsym fuel
    rcases ha_bd with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
    have ha_bd' : M6.bounded ⟨a0, a1, a2, a3, a4, a5⟩ := ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
    cases a5 with
    | succ w' =>
      obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') ha5
      have hv : (M6.mk a0 a1 a2 a3 a4 (w' + 1)).testBit (67 * 5 + fl67 (w' + 1)) = true := by
        unfold M6.testBit; rw [show (67 * 5 + fl67 (w' + 1)) / 67 = 5 by omega,
                               show (67 * 5 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
      have hsp := peel6_step_spec adj6 nonAdj6 hnon hsym fuel _ _ 5 (fl67 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
      have hpe : peel6 nonAdj6 (fuel + 1) ⟨a0, a1, a2, a3, a4, w' + 1⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
          peel6 nonAdj6 fuel (M6.land ⟨a0, a1, a2, a3, a4, w' + 1⟩ (nonAdj6 5 (fl67 (w' + 1))))
            (M6.clearAt ⟨r0, r1, r2, r3, r4, r5⟩ 5 (fl67 (w' + 1))) := by
        simp only [peel6, forceN_eq, M6.land, M6.clearAt]
      rw [hpe]; exact hsp
    | zero => cases a4 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') ha4
        have hv : (M6.mk a0 a1 a2 a3 (w' + 1) 0).testBit (67 * 4 + fl67 (w' + 1)) = true := by
          unfold M6.testBit; rw [show (67 * 4 + fl67 (w' + 1)) / 67 = 4 by omega,
                                 show (67 * 4 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
        have hsp := peel6_step_spec adj6 nonAdj6 hnon hsym fuel _ _ 4 (fl67 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
        have hpe : peel6 nonAdj6 (fuel + 1) ⟨a0, a1, a2, a3, w' + 1, 0⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
            peel6 nonAdj6 fuel (M6.land ⟨a0, a1, a2, a3, w' + 1, 0⟩ (nonAdj6 4 (fl67 (w' + 1))))
              (M6.clearAt ⟨r0, r1, r2, r3, r4, r5⟩ 4 (fl67 (w' + 1))) := by
          simp only [peel6, forceN_eq, M6.land, M6.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
          rfl
        rw [hpe]; exact hsp
      | zero => cases a3 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') ha3
          have hv : (M6.mk a0 a1 a2 (w' + 1) 0 0).testBit (67 * 3 + fl67 (w' + 1)) = true := by
            unfold M6.testBit; rw [show (67 * 3 + fl67 (w' + 1)) / 67 = 3 by omega,
                                   show (67 * 3 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
          have hsp := peel6_step_spec adj6 nonAdj6 hnon hsym fuel _ _ 3 (fl67 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
          have hpe : peel6 nonAdj6 (fuel + 1) ⟨a0, a1, a2, w' + 1, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
              peel6 nonAdj6 fuel (M6.land ⟨a0, a1, a2, w' + 1, 0, 0⟩ (nonAdj6 3 (fl67 (w' + 1))))
                (M6.clearAt ⟨r0, r1, r2, r3, r4, r5⟩ 3 (fl67 (w' + 1))) := by
            simp only [peel6, forceN_eq, M6.land, M6.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
            rfl
          rw [hpe]; exact hsp
        | zero => cases a2 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') ha2
            have hv : (M6.mk a0 a1 (w' + 1) 0 0 0).testBit (67 * 2 + fl67 (w' + 1)) = true := by
              unfold M6.testBit; rw [show (67 * 2 + fl67 (w' + 1)) / 67 = 2 by omega,
                                     show (67 * 2 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
            have hsp := peel6_step_spec adj6 nonAdj6 hnon hsym fuel _ _ 2 (fl67 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
            have hpe : peel6 nonAdj6 (fuel + 1) ⟨a0, a1, w' + 1, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
                peel6 nonAdj6 fuel (M6.land ⟨a0, a1, w' + 1, 0, 0, 0⟩ (nonAdj6 2 (fl67 (w' + 1))))
                  (M6.clearAt ⟨r0, r1, r2, r3, r4, r5⟩ 2 (fl67 (w' + 1))) := by
              simp only [peel6, forceN_eq, M6.land, M6.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
              rfl
            rw [hpe]; exact hsp
          | zero => cases a1 with
            | succ w' =>
              obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') ha1
              have hv : (M6.mk a0 (w' + 1) 0 0 0 0).testBit (67 * 1 + fl67 (w' + 1)) = true := by
                unfold M6.testBit; rw [show (67 * 1 + fl67 (w' + 1)) / 67 = 1 by omega,
                                       show (67 * 1 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
              have hsp := peel6_step_spec adj6 nonAdj6 hnon hsym fuel _ _ 1 (fl67 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
              have hpe : peel6 nonAdj6 (fuel + 1) ⟨a0, w' + 1, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
                  peel6 nonAdj6 fuel (M6.land ⟨a0, w' + 1, 0, 0, 0, 0⟩ (nonAdj6 1 (fl67 (w' + 1))))
                    (M6.clearAt ⟨r0, r1, r2, r3, r4, r5⟩ 1 (fl67 (w' + 1))) := by
                simp only [peel6, forceN_eq, M6.land, M6.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                rfl
              rw [hpe]; exact hsp
            | zero => cases a0 with
              | succ w' =>
                obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') ha0
                have hv : (M6.mk (w' + 1) 0 0 0 0 0).testBit (67 * 0 + fl67 (w' + 1)) = true := by
                  unfold M6.testBit; rw [show (67 * 0 + fl67 (w' + 1)) / 67 = 0 by omega,
                                         show (67 * 0 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
                have hsp := peel6_step_spec adj6 nonAdj6 hnon hsym fuel _ _ 0 (fl67 (w' + 1)) ha_bd' hr_bd hsub (by omega) hblt hv ih
                have hpe : peel6 nonAdj6 (fuel + 1) ⟨w' + 1, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
                    peel6 nonAdj6 fuel (M6.land ⟨w' + 1, 0, 0, 0, 0, 0⟩ (nonAdj6 0 (fl67 (w' + 1))))
                      (M6.clearAt ⟨r0, r1, r2, r3, r4, r5⟩ 0 (fl67 (w' + 1))) := by
                  simp only [peel6, forceN_eq, M6.land, M6.clearAt, show ∀ n, Nat.land 0 n = 0 from Nat.zero_and]
                  rfl
                rw [hpe]; exact hsp
              | zero =>
                have hpeel : peel6 nonAdj6 (fuel + 1) ⟨0, 0, 0, 0, 0, 0⟩ ⟨r0, r1, r2, r3, r4, r5⟩ =
                    ⟨r0, r1, r2, r3, r4, r5⟩ := rfl
                rw [hpeel]
                exact ⟨hr_bd, fun _ hx => hx, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
                  fun _ _ _ h1 h2 _ _ => (by rw [h1] at h2; cases h2)⟩

theorem greedy6_props (adj6 nonAdj6 : Nat → Nat → M6)
    (hnon : ∀ a b w, a < 6 → b < 67 → (nonAdj6 a b).testBit w = true →
      67 * a + b ≠ w ∧ (adj6 a b).testBit w = false)
    (hsym : ∀ u w, u < 402 → w < 402 →
      (adj6 (u / 67) (u % 67)).testBit w = (adj6 (w / 67) (w % 67)).testBit u) :
    ∀ (c : Nat) (rem : M6), rem.bounded →
      (greedy6 nonAdj6 c rem).bounded ∧
      (∀ x, (greedy6 nonAdj6 c rem).testBit x = true → rem.testBit x = true) ∧
      (∀ f : Fin (c + 1) → Nat,
        (∀ i, rem.testBit (f i) = true) →
        (∀ i, (greedy6 nonAdj6 c rem).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj6 (f i / 67) (f i % 67)).testBit (f j) = true) →
        False)
  | 0, rem, hbd => by
    refine ⟨hbd, fun _ hx => hx, fun f hf hnot _ _ => ?_⟩
    simp only [greedy6] at hnot
    have h1 := hf ⟨0, Nat.zero_lt_succ 0⟩
    have h2 := hnot ⟨0, Nat.zero_lt_succ 0⟩
    rw [h1] at h2; cases h2
  | c + 1, rem, hbd => by
    obtain ⟨hp_bd, hp_sub, _, hp_ind⟩ := peel6_sound adj6 nonAdj6 hnon hsym 32 rem rem hbd hbd (fun _ hx => hx)
    simp only [greedy6, M6.force_eq]
    cases hz : (peel6 nonAdj6 32 rem rem).isZero with
    | true =>
      have hz_bd : M6.bounded ⟨0, 0, 0, 0, 0, 0⟩ :=
        ⟨Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67,
         Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67⟩
      refine ⟨hz_bd, fun x hx => (by rw [M6.isZero_testBit _ rfl] at hx; cases hx), ?_⟩
      intro f hf _ hinj hadj
      let i0 : Fin (c + 2) := ⟨0, Nat.zero_lt_succ _⟩
      let i1 : Fin (c + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      have hne : i0 ≠ i1 := fun h => by have hv := congrArg Fin.val h; simp [i0, i1] at hv
      have h1 := hadj i0 i1 hne
      have h0 := hp_ind (f i0) (f i1) (hinj i0 i1 hne) (hf i0) (M6.isZero_testBit _ hz _)
        (hf i1) (M6.isZero_testBit _ hz _)
      rw [h0] at h1; cases h1
    | false =>
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy6_props adj6 nonAdj6 hnon hsym c (peel6 nonAdj6 32 rem rem) hp_bd
      refine ⟨hg_bd, fun x hx => hp_sub x (hg_sub x hx), fun f hf hnot hinj hadj => ?_⟩
      by_cases hex : ∃ i0 : Fin (c + 2), (peel6 nonAdj6 32 rem rem).testBit (f i0) = false
      · obtain ⟨i0, hi0⟩ := hex
        refine hg_no (fun j => f (fSkip (c + 1) i0 j)) ?_ (fun j => hnot (fSkip (c + 1) i0 j)) ?_ ?_
        · intro j
          cases htb : (peel6 nonAdj6 32 rem rem).testBit (f (fSkip (c + 1) i0 j)) with
          | true => rfl
          | false =>
            exfalso
            have hne := fSkip_ne (c + 1) i0 j
            have h1 := hadj i0 (fSkip (c + 1) i0 j) hne.symm
            have h2 := hp_ind (f i0) (f (fSkip (c + 1) i0 j)) (hinj _ _ hne.symm) (hf i0) hi0 (hf _) htb
            rw [h2] at h1; cases h1
        · intro a b hab heq
          exact hab (fSkip_inj (c + 1) i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
        · intro a b hab
          exact hadj _ _ (fun h => hab (fSkip_inj (c + 1) i0 h))
      · refine hg_no (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) ?_
          (fun j => hnot ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) ?_ ?_
        · intro j
          cases htb : (peel6 nonAdj6 32 rem rem).testBit (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) with
          | true => rfl
          | false => exact absurd ⟨_, htb⟩ hex
        · intro a b hab heq
          exact hinj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h))) heq
        · intro a b hab
          exact hadj _ _ (fun h => hab (Fin.ext (Fin.mk.inj h)))

private theorem noCliqueM6_branch (adj6 : Nat → Nat → M6) (k blk b : Nat) (m : M6)
    (hblk : blk < 6) (hb : b < 67) (hv : m.testBit (67 * blk + b) = true)
    (h1 : NoCliqueM6 adj6 k (M6.land (m.clearAt blk b) (adj6 blk b)))
    (h2 : NoCliqueM6 adj6 (k + 1) (m.clearAt blk b)) :
    NoCliqueM6 adj6 (k + 1) m := by
  intro f hf hinj hadj
  by_cases hex : ∃ i0 : Fin (k + 1), f i0 = 67 * blk + b
  · obtain ⟨i0, hi0⟩ := hex
    refine h1 (fun j => f (fSkip k i0 j)) ?_ ?_ ?_
    · intro j
      have hne := fSkip_ne k i0 j
      have hfv : f (fSkip k i0 j) ≠ 67 * blk + b := by rw [← hi0]; exact hinj _ _ hne
      rw [M6.land_testBit, M6.clearAt_testBit m blk b _ hblk hb hv]
      have hja : (adj6 blk b).testBit (f (fSkip k i0 j)) = true := by
        have ha := hadj i0 (fSkip k i0 j) hne.symm
        rw [hi0, show (67 * blk + b) / 67 = blk by omega, show (67 * blk + b) % 67 = b by omega] at ha
        exact ha
      simp [hf _, hfv, hja]
    · intro a b hab heq
      exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
    · intro a b hab
      exact hadj _ _ (fun h => hab (fSkip_inj k i0 h))
  · refine h2 f ?_ hinj hadj
    intro i
    have hne : f i ≠ 67 * blk + b := fun heq => hex ⟨i, heq⟩
    rw [M6.clearAt_testBit m blk b _ hblk hb hv]
    simp [hf i, hne]

private theorem branchLoop_step (adj6 : Nat → Nat → M6) (sub : M6 → Bool) (k n blk b : Nat) (m rem : M6)
    (hm_bd : m.bounded) (hr_bd : rem.bounded)
    (hblk : blk < 6) (hb : b < 67)
    (hvr : rem.testBit (67 * blk + b) = true)
    (hsub_m : ∀ x, rem.testBit x = true → m.testBit x = true)
    (hbase : ∀ f : Fin (k + 1) → Nat,
      (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
      (∀ i j, i ≠ j → f i ≠ f j) →
      (∀ i j, i ≠ j → (adj6 (f i / 67) (f i % 67)).testBit (f j) = true) → False)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM6 adj6 k m')
    (ih : ∀ m' rem', m'.bounded → rem'.bounded →
      (∀ x, rem'.testBit x = true → m'.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m'.testBit (f i) = true) → (∀ i, rem'.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj6 (f i / 67) (f i % 67)).testBit (f j) = true) → False) →
      branchLoop adj6 sub n m' rem' = true → NoCliqueM6 adj6 (k + 1) m')
    (h : Bool.casesOn (sub (M6.land (m.clearAt blk b) (adj6 blk b))) false
          (branchLoop adj6 sub n (m.clearAt blk b) (rem.clearAt blk b)) = true) :
    NoCliqueM6 adj6 (k + 1) m := by
  have hvm : m.testBit (67 * blk + b) = true := hsub_m _ hvr
  have hm'_bd : (m.clearAt blk b).bounded := M6.clearAt_bounded m blk b hm_bd hblk hvm hb
  have hr'_bd : (rem.clearAt blk b).bounded := M6.clearAt_bounded rem blk b hr_bd hblk hvr hb
  cases h1 : sub (M6.land (m.clearAt blk b) (adj6 blk b)) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    have hno1 := hsub_ok _ (M6.land_bounded_left _ _ hm'_bd) h1
    have hsub' : ∀ x, (rem.clearAt blk b).testBit x = true → (m.clearAt blk b).testBit x = true := by
      intro x hx
      rw [M6.clearAt_testBit rem blk b x hblk hb hvr, Bool.and_eq_true] at hx
      rw [M6.clearAt_testBit m blk b x hblk hb hvm, Bool.and_eq_true]
      exact ⟨hsub_m x hx.1, hx.2⟩
    have hbase' : ∀ f : Fin (k + 1) → Nat,
        (∀ i, (m.clearAt blk b).testBit (f i) = true) →
        (∀ i, (rem.clearAt blk b).testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj6 (f i / 67) (f i % 67)).testBit (f j) = true) → False := by
      intro f hf hnot hinj hadj
      refine hbase f ?_ ?_ hinj hadj
      · intro i
        have hi := hf i
        rw [M6.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        exact hi.1
      · intro i
        have hi := hf i
        rw [M6.clearAt_testBit m blk b _ hblk hb hvm, Bool.and_eq_true] at hi
        have hni := hnot i
        rw [M6.clearAt_testBit rem blk b _ hblk hb hvr, hi.2, Bool.and_true] at hni
        exact hni
    have hno2 := ih _ _ hm'_bd hr'_bd hsub' hbase' h
    exact noCliqueM6_branch adj6 k blk b m hblk hb hvm hno1 hno2

private theorem branchLoop_sound (adj6 : Nat → Nat → M6) (sub : M6 → Bool) (k : Nat)
    (hsub_ok : ∀ m', m'.bounded → sub m' = true → NoCliqueM6 adj6 k m') :
    ∀ (n : Nat) (m rem : M6),
      m.bounded → rem.bounded →
      (∀ x, rem.testBit x = true → m.testBit x = true) →
      (∀ f : Fin (k + 1) → Nat,
        (∀ i, m.testBit (f i) = true) → (∀ i, rem.testBit (f i) = false) →
        (∀ i j, i ≠ j → f i ≠ f j) →
        (∀ i j, i ≠ j → (adj6 (f i / 67) (f i % 67)).testBit (f j) = true) → False) →
      branchLoop adj6 sub n m rem = true →
      NoCliqueM6 adj6 (k + 1) m
  | 0, m, rem, _, _, _, hbase, h => by
    simp only [branchLoop] at h
    exact fun f hf hinj hadj => hbase f hf (fun i => M6.isZero_testBit rem h (f i)) hinj hadj
  | n + 1, m, rem, hm_bd, hr_bd, hsub_m, hbase, h => by
    have ih := branchLoop_sound adj6 sub k hsub_ok n
    simp only [branchLoop, M6.force_eq] at h
    cases rem with
    | mk g0 g1 g2 g3 g4 g5 =>
      rcases hr_bd with ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
      cases g5 with
      | succ w' =>
        obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') hg5
        have hvr : (M6.mk g0 g1 g2 g3 g4 (w' + 1)).testBit (67 * 5 + fl67 (w' + 1)) = true := by
          unfold M6.testBit; rw [show (67 * 5 + fl67 (w' + 1)) / 67 = 5 by omega,
                                 show (67 * 5 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
        cases m; simp only [forceN_eq] at h
        exact branchLoop_step adj6 sub k n 5 (fl67 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
          (by omega) hblt hvr hsub_m hbase hsub_ok ih h
      | zero => cases g4 with
        | succ w' =>
          obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') hg4
          have hvr : (M6.mk g0 g1 g2 g3 (w' + 1) 0).testBit (67 * 4 + fl67 (w' + 1)) = true := by
            unfold M6.testBit; rw [show (67 * 4 + fl67 (w' + 1)) / 67 = 4 by omega,
                                   show (67 * 4 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
          cases m; simp only [forceN_eq] at h
          exact branchLoop_step adj6 sub k n 4 (fl67 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
            (by omega) hblt hvr hsub_m hbase hsub_ok ih h
        | zero => cases g3 with
          | succ w' =>
            obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') hg3
            have hvr : (M6.mk g0 g1 g2 (w' + 1) 0 0).testBit (67 * 3 + fl67 (w' + 1)) = true := by
              unfold M6.testBit; rw [show (67 * 3 + fl67 (w' + 1)) / 67 = 3 by omega,
                                     show (67 * 3 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
            cases m; simp only [forceN_eq] at h
            exact branchLoop_step adj6 sub k n 3 (fl67 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
              (by omega) hblt hvr hsub_m hbase hsub_ok ih h
          | zero => cases g2 with
            | succ w' =>
              obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') hg2
              have hvr : (M6.mk g0 g1 (w' + 1) 0 0 0).testBit (67 * 2 + fl67 (w' + 1)) = true := by
                unfold M6.testBit; rw [show (67 * 2 + fl67 (w' + 1)) / 67 = 2 by omega,
                                       show (67 * 2 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
              cases m; simp only [forceN_eq] at h
              exact branchLoop_step adj6 sub k n 2 (fl67 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
                (by omega) hblt hvr hsub_m hbase hsub_ok ih h
            | zero => cases g1 with
              | succ w' =>
                obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') hg1
                have hvr : (M6.mk g0 (w' + 1) 0 0 0 0).testBit (67 * 1 + fl67 (w' + 1)) = true := by
                  unfold M6.testBit; rw [show (67 * 1 + fl67 (w' + 1)) / 67 = 1 by omega,
                                         show (67 * 1 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
                cases m; simp only [forceN_eq] at h
                exact branchLoop_step adj6 sub k n 1 (fl67 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
                  (by omega) hblt hvr hsub_m hbase hsub_ok ih h
              | zero => cases g0 with
                | succ w' =>
                  obtain ⟨htb, hblt⟩ := fl67_spec (w' + 1) (Nat.succ_pos w') hg0
                  have hvr : (M6.mk (w' + 1) 0 0 0 0 0).testBit (67 * 0 + fl67 (w' + 1)) = true := by
                    unfold M6.testBit; rw [show (67 * 0 + fl67 (w' + 1)) / 67 = 0 by omega,
                                           show (67 * 0 + fl67 (w' + 1)) % 67 = fl67 (w' + 1) by omega]; exact htb
                  cases m; simp only [forceN_eq] at h
                  exact branchLoop_step adj6 sub k n 0 (fl67 (w' + 1)) _ _ hm_bd ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
                    (by omega) hblt hvr hsub_m hbase hsub_ok ih h
                | zero =>
                  exact fun f hf hinj hadj =>
                    hbase f hf (fun i => M6.isZero_testBit ⟨0, 0, 0, 0, 0, 0⟩ rfl (f i)) hinj hadj

theorem checkAuto6_sound (adj6 nonAdj6 : Nat → Nat → M6)
    (hnon : ∀ a b w, a < 6 → b < 67 → (nonAdj6 a b).testBit w = true →
      67 * a + b ≠ w ∧ (adj6 a b).testBit w = false)
    (hsym : ∀ u w, u < 402 → w < 402 →
      (adj6 (u / 67) (u % 67)).testBit w = (adj6 (w / 67) (w % 67)).testBit u) :
    ∀ (k : Nat) (m : M6),
      m.bounded → checkAuto6 adj6 nonAdj6 k m = true → NoCliqueM6 adj6 k m
  | 0, _, _, h => by simp [checkAuto6] at h
  | 1, m, _, h => fun f hf _ _ => by
      simp only [checkAuto6] at h
      have h0 := hf ⟨0, Nat.zero_lt_succ 0⟩
      rw [M6.isZero_testBit m h] at h0; cases h0
  | k'' + 2, m, hm_bd, h => by
    have ih := checkAuto6_sound adj6 nonAdj6 hnon hsym (k'' + 1)
    simp only [checkAuto6, M6.force_eq] at h
    cases hmz : m.isZero with
    | true =>
      intro f hf _ _
      have h0 := hf ⟨0, Nat.zero_lt_succ _⟩
      rw [M6.isZero_testBit m hmz] at h0; cases h0
    | false =>
      rw [hmz] at h
      obtain ⟨hg_bd, hg_sub, hg_no⟩ := greedy6_props adj6 nonAdj6 hnon hsym (k'' + 1) m hm_bd
      exact branchLoop_sound adj6 (checkAuto6 adj6 nonAdj6 (k'' + 1)) (k'' + 1) ih
        402 m (greedy6 nonAdj6 (k'' + 1) m) hm_bd hg_bd hg_sub hg_no h

/-! ### Branching, Involution-Orbit Peeling, and `NoCliqueMask` Combiners -/

theorem noCliqueMask_branch (adj : Nat → Nat) (k v mask : Nat)
    (hv : mask.testBit v = true)
    (h1 : NoCliqueMask adj k ((mask ^^^ Nat.shiftLeft 1 v) &&& adj v))
    (h2 : NoCliqueMask adj (k + 1) (mask ^^^ Nat.shiftLeft 1 v)) :
    NoCliqueMask adj (k + 1) mask := by
  intro f hf hinj hadj
  by_cases hex : ∃ i0 : Fin (k + 1), f i0 = v
  · obtain ⟨i0, hi0⟩ := hex
    refine h1 (fun j => f (fSkip k i0 j)) ?_ ?_ ?_
    · intro j
      have hne := fSkip_ne k i0 j
      have hfv : f (fSkip k i0 j) ≠ v := by rw [← hi0]; exact hinj _ _ hne
      rw [Nat.testBit_and, testBit_clearBit mask v _ hv]
      have hja : (adj v).testBit (f (fSkip k i0 j)) = true := by
        rw [← hi0]; exact hadj i0 _ hne.symm
      simp [hf _, hfv, hja]
    · intro a b hab heq
      exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hinj _ _ h heq))
    · intro a b hab
      exact hadj _ _ (fun h => hab (fSkip_inj k i0 h))
  · refine h2 f ?_ hinj hadj
    intro i
    have hne : f i ≠ v := fun heq => hex ⟨i, heq⟩
    rw [testBit_clearBit mask v _ hv]
    simp [hf i, hne]

theorem noCliqueMask_peel_pair (adj : Nat → Nat) (σ : Nat → Nat)
    (k v s mask : Nat)
    (hv : mask.testBit v = true)
    (hs : mask.testBit s = true)
    (hσ_s : σ s = v)
    (hσ_inv : ∀ u, mask.testBit u = true → σ (σ u) = u)
    (hσ_mask : ∀ u, mask.testBit u = true → mask.testBit (σ u) = true)
    (hσ_adj : ∀ u w, mask.testBit u = true → mask.testBit w = true →
      (adj u).testBit w = true → (adj (σ u)).testBit (σ w) = true)
    (hsub : NoCliqueMask adj k ((mask ^^^ Nat.shiftLeft 1 v) &&& adj v))
    (hrest : NoCliqueMask adj (k + 1)
      (if s = v then mask ^^^ Nat.shiftLeft 1 v
       else (mask ^^^ Nat.shiftLeft 1 v) ^^^ Nat.shiftLeft 1 s)) :
    NoCliqueMask adj (k + 1) mask := by
  intro f hf hinj hadj
  have kill_v : ∀ g : Fin (k + 1) → Nat,
      (∀ i, mask.testBit (g i) = true) →
      (∀ i j, i ≠ j → g i ≠ g j) →
      (∀ i j, i ≠ j → (adj (g i)).testBit (g j) = true) →
      (∃ i0, g i0 = v) → False := by
    intro g hg hgi hga ⟨i0, hi0⟩
    refine hsub (fun j => g (fSkip k i0 j)) ?_ ?_ ?_
    · intro j
      have hne := fSkip_ne k i0 j
      have hgv : g (fSkip k i0 j) ≠ v := by rw [← hi0]; exact hgi _ _ hne
      rw [Nat.testBit_and, testBit_clearBit mask v _ hv]
      have hja : (adj v).testBit (g (fSkip k i0 j)) = true := by
        rw [← hi0]; exact hga i0 _ hne.symm
      simp [hg _, hgv, hja]
    · intro a b hab heq
      exact hab (fSkip_inj k i0 (Decidable.byContradiction fun h => hgi _ _ h heq))
    · intro a b hab
      exact hga _ _ (fun h => hab (fSkip_inj k i0 h))
  by_cases hexV : ∃ i0 : Fin (k + 1), f i0 = v
  · exact kill_v f hf hinj hadj hexV
  · by_cases hexS : ∃ i0 : Fin (k + 1), f i0 = s
    · obtain ⟨i0, hi0⟩ := hexS
      refine kill_v (fun i => σ (f i))
        (fun i => hσ_mask (f i) (hf i))
        (fun i j hij heq => hinj i j hij (by
          have h1 := congrArg σ heq
          rw [hσ_inv (f i) (hf i), hσ_inv (f j) (hf j)] at h1
          exact h1))
        (fun i j hij => hσ_adj (f i) (f j) (hf i) (hf j) (hadj i j hij))
        ⟨i0, by rw [hi0, hσ_s]⟩
    · refine hrest f ?_ hinj hadj
      intro i
      have hneV : f i ≠ v := fun heq => hexV ⟨i, heq⟩
      have hneS : f i ≠ s := fun heq => hexS ⟨i, heq⟩
      split
      · rw [testBit_clearBit mask v _ hv]; simp [hf i, hneV]
      · next hsvn =>
        have hs1 : (mask ^^^ Nat.shiftLeft 1 v).testBit s = true := by
          rw [testBit_clearBit mask v _ hv]; simp [hs, hsvn]
        rw [testBit_clearBit _ s _ hs1, testBit_clearBit mask v _ hv]
        simp [hf i, hneV, hneS]

def peelMaskPair (mask v s : Nat) : Nat :=
  if s == v then mask ^^^ Nat.shiftLeft 1 v
  else (mask ^^^ Nat.shiftLeft 1 v) ^^^ Nat.shiftLeft 1 s

theorem peelMaskPair_sub (mask v s x : Nat) (hv : mask.testBit v = true) (hs : mask.testBit s = true) :
    (peelMaskPair mask v s).testBit x =
      (mask.testBit x && decide (x ≠ v) && decide (x ≠ s)) := by
  unfold peelMaskPair
  by_cases hsv : s = v
  · subst hsv
    simp only [beq_self_eq_true, ite_true]
    rw [testBit_clearBit mask s x hv]
    cases mask.testBit x <;> by_cases hxs : x = s <;> simp [hxs]
  · have hb : (s == v) = false := beq_false_of_ne hsv
    simp only [hb, Bool.false_eq_true, ite_false]
    have hs1 : (mask ^^^ Nat.shiftLeft 1 v).testBit s = true := by
      rw [testBit_clearBit mask v s hv]; simp [hs, hsv]
    rw [testBit_clearBit _ s x hs1, testBit_clearBit mask v x hv]

theorem peelMaskPair_inv (σ : Nat → Nat) (mask v s : Nat)
    (hv : mask.testBit v = true) (hs : mask.testBit s = true)
    (hσ_v : σ v = s) (hσ_s : σ s = v)
    (hσ_inv : ∀ u, mask.testBit u = true → σ (σ u) = u)
    (hσ_mask : ∀ u, mask.testBit u = true → mask.testBit (σ u) = true) :
    ∀ u, (peelMaskPair mask v s).testBit u = true →
      (peelMaskPair mask v s).testBit (σ u) = true := by
  intro u hu
  rw [peelMaskPair_sub mask v s u hv hs, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at hu
  rw [peelMaskPair_sub mask v s (σ u) hv hs, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨⟨hσ_mask u hu.1.1, ?_⟩, ?_⟩
  · intro heq
    have h1 := congrArg σ heq
    rw [hσ_inv u hu.1.1, hσ_v] at h1
    exact hu.2 h1
  · intro heq
    have h1 := congrArg σ heq
    rw [hσ_inv u hu.1.1, hσ_s] at h1
    exact hu.1.2 h1

theorem lt_two_pow_402_of_shr (m : Nat) (h : (Nat.shiftRight m 402 == 0) = true) :
    m < 2 ^ 402 := by
  have h0 : m / 2 ^ 402 = 0 := by
    rw [← Nat.shiftRight_eq_div_pow]; exact eq_of_beq h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 402)).mp h0

theorem noCliqueMask_auto6 (adj : Nat → Nat) (adj6 nonAdj6 : Nat → Nat → M6)
    (hadj_eq : ∀ u w, u < 402 → (adj6 (u / 67) (u % 67)).testBit w = (adj u).testBit w)
    (hnon : ∀ a b w, a < 6 → b < 67 → (nonAdj6 a b).testBit w = true →
      67 * a + b ≠ w ∧ (adj6 a b).testBit w = false)
    (hsym : ∀ u w, u < 402 → w < 402 →
      (adj6 (u / 67) (u % 67)).testBit w = (adj6 (w / 67) (w % 67)).testBit u)
    (k mask : Nat)
    (hlt : (Nat.shiftRight mask 402 == 0) = true)
    (hchk : checkAuto6 adj6 nonAdj6 k (M6.ofNat mask) = true) :
    NoCliqueMask adj k mask := by
  have hlt402 := lt_two_pow_402_of_shr mask hlt
  have hno6 := checkAuto6_sound adj6 nonAdj6 hnon hsym k (M6.ofNat mask) (M6.ofNat_bounded mask) hchk
  intro f hf hinj hadj
  have hflt : ∀ i, f i < 402 := fun i => Decidable.byContradiction fun hge => by
    have htb := hf i
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt402 (Nat.pow_le_pow_right (by omega) (by omega)))] at htb
    cases htb
  refine hno6 f (fun i => by rw [M6.ofNat_testBit]; simp [hflt i, hf i]) hinj ?_
  intro i j hij
  rw [hadj_eq (f i) (f j) (hflt i)]
  exact hadj i j hij

theorem noCliqueMask_branch_eq (adj : Nat → Nat) (k v mask maskW maskWo : Nat)
    (hchk : (mask.testBit v && (maskWo == (mask ^^^ Nat.shiftLeft 1 v)) &&
             (maskW == (maskWo &&& adj v))) = true)
    (h1 : NoCliqueMask adj k maskW)
    (h2 : NoCliqueMask adj (k + 1) maskWo) :
    NoCliqueMask adj (k + 1) mask := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hv, hwo⟩, hw⟩
  rw [hwo] at h2 hw
  rw [hw] at h1
  exact noCliqueMask_branch adj k v mask hv h1 h2

def checkPeelTriples (adj σ : Nat → Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | mask, [] => mask == 0
  | mask, (v, s, sub) :: rest =>
      mask.testBit v && mask.testBit s && (σ v == s) && (σ s == v) &&
      (sub == ((mask ^^^ Nat.shiftLeft 1 v) &&& adj v)) &&
      checkPeelTriples adj σ (peelMaskPair mask v s) rest

def peelTriplesOK (adj : Nat → Nat) (k : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (_, _, sub) :: rest => NoCliqueMask adj k sub ∧ peelTriplesOK adj k rest

theorem noCliqueMask_peel_list (adj σ : Nat → Nat) (k : Nat)
    (hσ_inv : ∀ u, σ (σ u) = u)
    (hσ_adj : ∀ u w, (adj u).testBit w = true → (adj (σ u)).testBit (σ w) = true) :
    ∀ (ps : List (Nat × Nat × Nat)) (mask : Nat),
      (∀ u, mask.testBit u = true → mask.testBit (σ u) = true) →
      checkPeelTriples adj σ mask ps = true →
      peelTriplesOK adj k ps →
      NoCliqueMask adj (k + 1) mask
  | [], mask, _, hchk, _ => by
    have hm0 : mask = 0 := eq_of_beq hchk
    intro f hf _ _
    have h0 := hf ⟨0, Nat.zero_lt_succ _⟩
    rw [hm0, Nat.zero_testBit] at h0; cases h0
  | (v, s, sub) :: rest, mask, hmask, hchk, hok => by
    simp only [checkPeelTriples, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hv, hs⟩, hσv⟩, hσs⟩, hsub_eq⟩, hrest_chk⟩
    rcases hok with ⟨hsub_ok, hrest_ok⟩
    rw [hsub_eq] at hsub_ok
    have hnext_inv := peelMaskPair_inv σ mask v s hv hs hσv hσs (fun u _ => hσ_inv u) hmask
    have hnext_no := noCliqueMask_peel_list adj σ k hσ_inv hσ_adj rest
      (peelMaskPair mask v s) hnext_inv hrest_chk hrest_ok
    have hrest_eq :
        (if s = v then mask ^^^ Nat.shiftLeft 1 v
         else (mask ^^^ Nat.shiftLeft 1 v) ^^^ Nat.shiftLeft 1 s) = peelMaskPair mask v s := by
      unfold peelMaskPair
      by_cases hsv : s = v
      · subst hsv; simp
      · have hb : (s == v) = false := beq_false_of_ne hsv
        simp [hsv, hb]
    rw [← hrest_eq] at hnext_no
    exact noCliqueMask_peel_pair adj σ k v s mask hv hs hσs (fun u _ => hσ_inv u) hmask
      (fun u w _ _ ha => hσ_adj u w ha) hsub_ok hnext_no

end LeapsInBounds.Proofs.Ramsey615
