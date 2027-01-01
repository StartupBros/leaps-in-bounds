import LeapsInBounds.Proofs.Zarankiewicz18.Light

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-!
Relabelling a packed prefix. The keys of the rows are fields of one number, so exchanging
columns is a few operations for all rows together. A stored witness gives column exchanges
and an order of some rows. It is accepted when the relabelled rows are smaller.
-/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

theorem cond_and' {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := cond_and h

/-- Exchange bits `b` and `b+d` for every bit `b` of `m`. -/
noncomputable def swz (m d Z : Nat) : Nat :=
  force (Nat.land (Nat.xor (Nat.shiftRight Z d) Z) m) fun t => Nat.xor (Nat.xor Z t) (Nat.shiftLeft t d)

def ss (m d b : Nat) : Nat :=
  if m.testBit b = true then b + d else if d ≤ b ∧ m.testBit (b-d) = true then b - d else b

theorem swz_bit {m d : Nat} (Z b : Nat) (h : ∀ b, m.testBit b = true → m.testBit (b+d) = false) :
    (swz m d Z).testBit b = Z.testBit (ss m d b) := by
  unfold swz; rw [force_eq]
  show ((Z ^^^ (((Z >>> d) ^^^ Z) &&& m)) ^^^ ((((Z >>> d) ^^^ Z) &&& m) <<< d)).testBit b = _
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  unfold ss
  by_cases e : m.testBit b = true
  · have n : ¬ (d ≤ b ∧ m.testBit (b-d) = true) := by
      rintro ⟨l, g⟩; have := h _ g; rw [Nat.sub_add_cancel l, e] at this; simp at this
    have n' : (decide (b ≥ d) && m.testBit (b-d)) = false := by
      cases q : m.testBit (b-d)
      · simp
      · have : ¬ d ≤ b := fun l => n ⟨l, q⟩
        simp; omega
    rw [ite_eq_left e, e, Nat.add_comm d b]
    have : (decide (b ≥ d) && ((Z.testBit (d + (b-d)) ^^ Z.testBit (b-d)) && m.testBit (b-d))) = false := by
      rw [Bool.and_comm _ (m.testBit _), ← Bool.and_assoc, n']; rfl
    rw [this]; cases Z.testBit (b+d) <;> cases Z.testBit b <;> rfl
  · have e' : m.testBit b = false := by simpa using e
    rw [ite_eq_right e, e']
    by_cases n : d ≤ b ∧ m.testBit (b-d) = true
    · rw [ite_eq_left n, n.2, show d + (b-d) = b by omega]
      have : decide (b ≥ d) = true := by simpa using n.1
      rw [this]; cases Z.testBit (b-d) <;> cases Z.testBit b <;> cases Z.testBit (d+b) <;> rfl
    · rw [ite_eq_right n]
      have : (decide (b ≥ d) && ((Z.testBit (d + (b-d)) ^^ Z.testBit (b-d)) && m.testBit (b-d))) = false := by
        cases q : m.testBit (b-d)
        · simp
        · have : ¬ d ≤ b := fun l => n ⟨l, q⟩
          simp; omega
      rw [this]; simp

/-- The exchange `m`, `d` stays inside `k` columns and has no overlaps. -/
noncomputable def okSw (k m d : Nat) : Bool :=
  cond (Nat.beq (Nat.land m (Nat.shiftLeft m d)) 0) (Nat.blt (Nat.shiftLeft m d) (Nat.pow 2 k)) false

theorem okSw_sound {k m d : Nat} (h : okSw k m d = true) :
    (∀ b, m.testBit b = true → b + d < k) ∧ ∀ b, m.testBit b = true → m.testBit (b+d) = false := by
  obtain ⟨h1, h2⟩ := cond_and h
  have h1 : m &&& (m <<< d) = 0 := Nat.eq_of_beq_eq_true h1
  have h2 : m <<< d < 2^k := Nat.le_of_ble_eq_true h2
  have up : ∀ b, m.testBit b = true → (m <<< d).testBit (b+d) = true := by
    intro b hb; rw [Nat.testBit_shiftLeft]; simp [hb]
  constructor
  · intro b hb
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp (Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit (up b hb)) h2)
  · intro b hb
    have := congrArg (fun n => n.testBit (b+d)) h1
    simpa [Nat.testBit_and, up b hb] using this

theorem ss_ss {m d : Nat} (h : ∀ b, m.testBit b = true → m.testBit (b+d) = false) (b : Nat) : ss m d (ss m d b) = b := by
  by_cases e : m.testBit b = true
  · have : ss m d b = b + d := by rw [ss, ite_eq_left e]
    rw [this, ss, h b e, ite_eq_right (by simp), ite_eq_left ⟨by omega, by rw [Nat.add_sub_cancel]; exact e⟩]; omega
  · by_cases n : d ≤ b ∧ m.testBit (b-d) = true
    · have : ss m d b = b - d := by rw [ss, ite_eq_right e, ite_eq_left n]
      rw [this, ss, ite_eq_left n.2]; omega
    · have : ss m d b = b := by rw [ss, ite_eq_right e, ite_eq_right n]
      rw [this, this]

theorem ss_lt {k m d : Nat} (h : ∀ b, m.testBit b = true → b + d < k) {b : Nat} (hb : b < k) : ss m d b < k := by
  unfold ss; split
  · exact h b (by assumption)
  · split <;> omega

theorem ss_ge {k m d : Nat} (h : ∀ b, m.testBit b = true → b + d < k) {b : Nat} (hb : k ≤ b) : ss m d b = b := by
  unfold ss
  rw [ite_eq_right (by intro e; have := h b e; omega), ite_eq_right (by rintro ⟨l, e⟩; have := h _ e; omega)]

theorem key_bit {k x : Nat} (hx : x < 2^k) (b : Nat) :
    (key k x).testBit b = if b < k then x.testBit b else (k - bits k x).testBit (b - k) := by
  show ((k - bits k x) * 2^k + x).testBit b = _
  rw [Nat.mul_comm]; exact Nat.testBit_two_pow_mul_add _ hx b

theorem swap_cols {k m d : Nat} (h : okSw k m d = true) {cs : List I} (hk : cs.length = k) :
    ∃ cs' : List I, cs'.Perm cs ∧ ∀ p : I → Bool, key k (mask p cs') = swz m d (key k (mask p cs)) := by
  obtain ⟨h1, h2⟩ := okSw_sound h
  let l := (List.range k).map fun s => cs.getD (ss m d s) 0
  have pr : ((List.range k).map (ss m d)).Perm (List.range k) := by
    apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr
    · intro j; rw [List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ss_lt h1 (List.mem_range.mp hi)
      · intro hj; exact ⟨ss m d j, List.mem_range.mpr (ss_lt h1 hj), ss_ss h2 j⟩
    · apply List.Nodup.map_on _ List.nodup_range
      intro x _ y _ e; rw [← ss_ss h2 x, e, ss_ss h2 y]
  have q := pr.map fun s => cs.getD s 0
  have e : (List.range k).map (fun s => cs.getD s 0) = cs := by
    apply List.ext_getElem (by simp [hk])
    intro i h1 h2; simp at h1; simp [hk ▸ h1]
  rw [e, List.map_map] at q
  have pl : l.Perm cs := q
  refine ⟨l, pl, fun p => ?_⟩
  have ll : l.length = k := by simp [l]
  have f1 := fits p l; have f2 := fits p cs
  rw [ll] at f1; rw [hk] at f2
  have c1 := count p l; have c2 := count p cs
  rw [ll] at c1; rw [hk] at c2
  have be : bits k (mask p l) = bits k (mask p cs) := by rw [c1, c2]; exact (pl.filter p).length_eq
  have mb : ∀ (cs : List I) s, s < cs.length → (mask p cs).testBit s = p (cs.getD s 0) := by
    intro cs
    induction cs with
    | nil => intro s h; simp at h
    | cons c cs ih =>
      intro s h
      cases s with
      | zero => rw [Nat.testBit_zero]; cases e : p c <;> simp [mask, e]
      | succ s =>
        have : mask p (c::cs) / 2 = mask p cs := by simp only [mask]; split <;> omega
        rw [Nat.testBit_succ, this, ih s (by simpa using h)]; simp
  apply Nat.eq_of_testBit_eq; intro b
  rw [swz_bit _ _ h2, key_bit f1]
  by_cases lt : b < k
  · rw [ite_eq_left lt, key_bit f2, ite_eq_left (ss_lt h1 lt), mb l b (by omega), mb cs _ (by rw [hk]; exact ss_lt h1 lt)]
    simp [l, lt]
  · rw [ite_eq_right lt, ss_ge h1 (by omega), key_bit f2, ite_eq_right lt, be]

/-! ### all rows together -/

theorem rep_bit {w M : Nat} (hM : M < 2^w) (hw : 0 < w) (n b : Nat) :
    (M * ones w n).testBit b = (decide (b / w < n) && M.testBit (b % w)) := by
  induction n generalizing b with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, split_bit hM]
    by_cases lt : b < w
    · rw [ite_eq_left lt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; simp
    · rw [ite_eq_right lt, ih]
      have a : b / w = (b-w)/w + 1 := by rw [Nat.div_eq_sub_div hw (by omega)]
      rw [a, ← Nat.mod_eq_sub_mod (by omega)]; simp

theorem fld_bit (w Z r c : Nat) : (fld w Z r).testBit c = (decide (c < w) && Z.testBit (w*r+c)) := by
  show ((Z >>> (w*r)) % 2^w).testBit c = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem swz_field {w k M d n r : Nat} (Z : Nat) (hk : k ≤ w) (h : okSw k M d = true) (hr : r < n) :
    fld w (swz (M * ones w n) d Z) r = swz M d (fld w Z r) := by
  obtain ⟨h1, h2⟩ := okSw_sound h
  by_cases w0 : w = 0
  · subst w0
    have z : ∀ Z, fld 0 Z r = 0 := fun Z => by show _ % 2^0 = 0; omega
    rw [z, z]
    apply Nat.eq_of_testBit_eq; intro b; rw [swz_bit _ _ h2]; simp
  have hw : 0 < w := by omega
  have hM : M < 2^w := by
    apply Nat.lt_pow_two_of_testBit; intro b hb
    cases e : M.testBit b with
    | false => rfl
    | true => have := h1 b e; omega
  have dm : ∀ c r, c < w → (w*r+c)/w = r ∧ (w*r+c)%w = c := by
    intro c r hc
    exact ⟨by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hc]; omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]⟩
  have dis : ∀ b, (M * ones w n).testBit b = true → (M * ones w n).testBit (b+d) = false := by
    intro b hb
    rw [rep_bit hM hw, Bool.and_eq_true] at hb
    have a := h1 _ hb.2
    have e : b + d = w*(b/w) + (b%w+d) := by have := Nat.div_add_mod b w; omega
    have := dm (b%w+d) (b/w) (by omega)
    rw [rep_bit hM hw, e, this.2, h2 _ hb.2]; simp
  apply Nat.eq_of_testBit_eq; intro c
  rw [fld_bit, swz_bit _ _ dis, swz_bit _ _ h2, fld_bit]
  by_cases lt : c < w
  · have : ss (M * ones w n) d (w*r+c) = w*r + ss M d c := by
      unfold ss
      have b1 : (M * ones w n).testBit (w*r+c) = M.testBit c := by
        rw [rep_bit hM hw, (dm c r lt).1, (dm c r lt).2]; simp [hr]
      rw [b1]
      split
      · omega
      · by_cases n' : d ≤ c ∧ M.testBit (c-d) = true
        · have b2 : (M * ones w n).testBit (w*r+c-d) = true := by
            have := dm (c-d) r (by omega)
            rw [show w*r+c-d = w*r+(c-d) by omega, rep_bit hM hw, this.1, this.2, n'.2]; simp [hr]
          rw [ite_eq_left n', ite_eq_left ⟨by omega, b2⟩]; omega
        · rw [ite_eq_right n', ite_eq_right]
          rintro ⟨l, b⟩
          rw [rep_bit hM hw, Bool.and_eq_true] at b
          have a := h1 _ b.2
          have e : w*r+c = w*((w*r+c-d)/w) + ((w*r+c-d)%w+d) := by have := Nat.div_add_mod (w*r+c-d) w; omega
          have x := dm ((w*r+c-d)%w+d) ((w*r+c-d)/w) (by omega)
          have y := dm c r lt
          rw [e] at y; rw [x.1, x.2] at y
          apply n'; refine ⟨by omega, ?_⟩
          rw [show c - d = (w*r+c-d)%w by omega]; exact b.2
    rw [this]
    have l2 := ss_lt (k := w) (fun b hb => by have := h1 b hb; omega) lt (m := M) (d := d)
    simp [lt, l2]
  · have g : ss M d c = c := ss_ge (k := w) (fun b hb => by have := h1 b hb; omega) (by omega)
    rw [g]; simp [lt]

/-- Column exchanges, applied in order. -/
inductive Sw where
  | fin
  | ex (M d : Nat) (next : Sw)

noncomputable def okAll (k : Nat) : Sw → Bool :=
  Sw.rec (motive := fun _ => Bool) true (fun M d _ r => cond (okSw k M d) r false)
noncomputable def swAll (O : Nat) : Sw → Nat → Nat :=
  Sw.rec (motive := fun _ => Nat → Nat) (fun Z => Z) (fun M d _ ih Z => force (swz (Nat.mul M O) d Z) ih)

theorem swAll_sound {w k n : Nat} (hk : k ≤ w) : ∀ (s : Sw) (Z : Nat) (cs : List I) (f : Nat → I → Bool), cs.length = k → okAll k s = true →
    (∀ r < n, fld w Z r = key k (mask (f r) cs)) →
    ∃ cs' : List I, cs'.Perm cs ∧ ∀ r < n, fld w (swAll (ones w n) s Z) r = key k (mask (f r) cs') := by
  intro s
  induction s with
  | fin => intro Z cs f _ _ h; exact ⟨cs, .refl _, h⟩
  | ex M d s ih =>
    intro Z cs f len ok h
    have ok : cond (okSw k M d) (okAll k s) false = true := ok
    obtain ⟨o1, o2⟩ := cond_and ok
    obtain ⟨cs1, p1, e1⟩ := swap_cols o1 len
    obtain ⟨cs2, p2, e2⟩ := ih (swz (M * ones w n) d Z) cs1 f (p1.length_eq.trans len) o2 (by
      intro r hr; rw [swz_field Z hk o1 hr, h r hr, e1])
    refine ⟨cs2, p2.trans p1, fun r hr => ?_⟩
    rw [← e2 r hr]
    show fld w (force (swz (Nat.mul M (ones w n)) d Z) (swAll (ones w n) s)) r = _
    rw [force_eq]; rfl

/-! ### comparing -/

def enc (w : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | x::l => enc w (acc * 2^w + x) l

theorem enc_lt {w : Nat} : ∀ (u v : List Nat) (a b : Nat), u.length = v.length → (∀ x ∈ u, x < 2^w) → (∀ x ∈ v, x < 2^w) →
    enc w a u < enc w b v → a < b ∨ (a = b ∧ ∀ s t, Less (u ++ s) (v ++ t)) := by
  intro u
  induction u with
  | nil =>
    intro v a b len _ _ h
    have : v = [] := List.eq_nil_of_length_eq_zero len.symm
    subst this; exact Or.inl h
  | cons x u ih =>
    intro v a b len hu hv h
    cases v with
    | nil => simp at len
    | cons y v =>
      have hx := hu x (by simp); have hy := hv y (by simp)
      rcases ih v _ _ (by simpa using len) (fun z hz => hu z (by simp [hz])) (fun z hz => hv z (by simp [hz])) h with lt | ⟨e, l⟩
      · rcases Nat.lt_trichotomy a b with c | c | c
        · exact Or.inl c
        · subst c; exact Or.inr ⟨rfl, fun s t => List.Lex.rel (by omega)⟩
        · have := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt c)
          rw [Nat.succ_mul] at this; omega
      · have ab : a = b := by
          have h1 := congrArg (· / 2^w) e
          simp only [Nat.mul_comm _ (2^w)] at h1
          rwa [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy] at h1
        subst ab
        have : x = y := by omega
        subst this; exact Or.inr ⟨rfl, fun s t => List.Lex.cons (l s t)⟩

/-- Join the fields of `Z` at the places in the list. -/
noncomputable def gat (w Z : Nat) : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun r _ ih acc => force (Nat.add (Nat.mul acc (Nat.pow 2 w)) (fld w Z r)) ih)
theorem gat_eq (w Z : Nat) : ∀ l acc, gat w Z l acc = enc w acc (l.map (fld w Z)) := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons r l ih => intro acc; show force _ (gat w Z l) = _; rw [force_eq, ih]; rfl

/-- Different places below `n`. -/
noncomputable def dis (n : Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun r _ ih used => cond (Nat.blt r n) (cond (Nat.beq (Nat.land used (Nat.pow 2 r)) 0) (ih (Nat.lor used (Nat.pow 2 r))) false) false)

theorem dis_sound {n : Nat} : ∀ (l : List Nat) used, dis n l used = true → l.Nodup ∧ ∀ r ∈ l, r < n ∧ used.testBit r = false := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons r l ih =>
    intro used h
    have h : cond (Nat.blt r n) (cond (Nat.beq (Nat.land used (Nat.pow 2 r)) 0) (dis n l (Nat.lor used (Nat.pow 2 r))) false) false = true := h
    obtain ⟨h1, h⟩ := cond_and h
    obtain ⟨h2, h⟩ := cond_and h
    have us : used.testBit r = false := by
      have e : used &&& 2^r = 0 := Nat.eq_of_beq_eq_true h2
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using congrArg (fun n => n.testBit r) e
    obtain ⟨a, b⟩ := ih _ h
    have bit : ∀ j, (Nat.lor used (Nat.pow 2 r)).testBit j = (used.testBit j || decide (r = j)) := by
      intro j; show (used ||| 2^r).testBit j = _; rw [Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨List.nodup_cons.mpr ⟨fun hr => ?_, a⟩, ?_⟩
    · have := (b r hr).2; rw [bit] at this; simp at this
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨Nat.le_of_ble_eq_true h1, us⟩
      · have := b s hs; rw [bit, Bool.or_eq_false_iff] at this; exact ⟨this.1, this.2.1⟩

/-- `kc` joins the keys of `n` rows, latest row lowest. -/
noncomputable def lower (k w O n kc : Nat) (s : Sw) (rho : List Nat) : Bool :=
  cond (cond (okAll k s) (cond (dis n rho 0) (Nat.ble (List.length rho) n) false) false)
    (force (swAll O s kc) fun Z => Nat.blt (gat w Z rho 1) (Nat.shiftRight kc (Nat.mul w (Nat.sub n (List.length rho))))) false

theorem code_fld {w : Nat} : ∀ (a : List Nat) r (h : r < a.length), (∀ x ∈ a, x < 2^w) → fld w (codeOf w a) r = a[r] := by
  intro a
  induction a with
  | nil => intro r h; simp at h
  | cons x a ih =>
    intro r h hx
    have x0 := hx x (by simp)
    show ((codeOf w a * 2^w + x) >>> (w*r)) % 2^w = _
    cases r with
    | zero => simp [Nat.mul_comm _ (2^w), Nat.mul_add_mod, Nat.mod_eq_of_lt x0]
    | succ r =>
      rw [Nat.mul_succ, Nat.add_comm (w*r), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ w, Nat.mul_comm,
        Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt x0]
      exact ih r (by simpa using h) fun y hy => hx y (by simp [hy])

theorem code_drop {w : Nat} : ∀ (a : List Nat) m, m ≤ a.length → (∀ x ∈ a, x < 2^w) → codeOf w a >>> (w*m) = codeOf w (a.drop m) := by
  intro a
  induction a with
  | nil => intro m h _; have : m = 0 := by simpa using h
           subst this; rfl
  | cons x a ih =>
    intro m h hx
    have x0 := hx x (by simp)
    cases m with
    | zero => simp
    | succ m =>
      show (codeOf w a * 2^w + x) >>> (w*(m+1)) = _
      rw [Nat.mul_succ, Nat.add_comm (w*m), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ w, Nat.mul_comm (codeOf w a),
        Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt x0]
      exact ih m (by simpa using h) fun y hy => hx y (by simp [hy])

theorem code_enc {w : Nat} (a : List Nat) : codeOf w a = enc w 1 a.reverse := by
  have app : ∀ (u v : List Nat) acc, enc w acc (u ++ v) = enc w (enc w acc u) v := by
    intro u; induction u with
    | nil => intro v acc; rfl
    | cons x u ih => intro v acc; exact ih v _
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.reverse_cons, app, ← ih]; rfl

theorem not_lower {M : Square} {rs cs : List I} (can : Canon M rs cs) (nd : rs.Nodup) {w : Nat} {a t : List Nat} {s : Sw} {rho : List Nat}
    (hw : cs.length ≤ w) (fit : ∀ x ∈ a, key cs.length x < 2^w)
    (e : encode M rs cs = a.reverse ++ t)
    (h : lower cs.length w (ones w a.length) a.length (codeOf w (a.map (key cs.length))) s rho = true) : False := by
  obtain ⟨h0, h⟩ := cond_and h
  obtain ⟨o1, h0⟩ := cond_and h0
  obtain ⟨o2, o3⟩ := cond_and h0
  have o3 : rho.length ≤ a.length := Nat.le_of_ble_eq_true o3
  obtain ⟨d1, d2⟩ := dis_sound rho 0 o2
  rw [force_eq, gat_eq] at h
  have h := Nat.le_of_ble_eq_true h
  have len : a.length ≤ rs.length := by
    have := congrArg List.length e; simp [encode] at this; omega
  have fit' : ∀ x ∈ a.map (key cs.length), x < 2^w := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact fit y hy
  -- the row at place `r`
  let ro : Nat → I := fun r => rs.getD (a.length - 1 - r) 0
  have row : ∀ r (hr : r < a.length), a[r] = mask (M (ro r)) cs := by
    intro r hr
    have q := congrArg (fun z => z[a.length-1-r]?) e
    simp only [encode] at q
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), List.getElem?_map,
      List.getElem?_eq_getElem (show a.length-1-r < rs.length by omega), show a.length - 1 - (a.length-1-r) = r by omega,
      List.getElem?_eq_getElem hr] at q
    simp only [Option.map_some, Option.some.injEq] at q
    rw [← q]; simp [ro, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a.length-1-r < rs.length by omega)]
  obtain ⟨cs', pc, hf⟩ := swAll_sound (n := a.length) hw s (codeOf w (a.map (key cs.length))) cs (fun r => M (ro r)) rfl o1 (by
    intro r hr; rw [code_fld _ r (by simpa using hr) fit', List.getElem_map, row r hr])
  have e1 : rho.map (fld w (swAll (ones w a.length) s (codeOf w (a.map (key cs.length))))) =
      rho.map fun r => key cs.length (mask (M (ro r)) cs') := List.map_congr_left fun r hr => hf r (d2 r hr).1
  have e2 : Nat.shiftRight (codeOf w (a.map (key cs.length))) (Nat.mul w (Nat.sub a.length rho.length)) =
      enc w 1 ((a.map (key cs.length)).drop (a.length - rho.length)).reverse := by
    rw [← code_enc]; exact code_drop _ _ (by simp) fit'
  rw [e1, e2] at h
  have ll : ((a.map (key cs.length)).drop (a.length - rho.length)).reverse.length = rho.length := by simp; omega
  have lt := enc_lt _ _ 1 1 (by rw [ll]; simp) (by
      intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rw [← hf r (d2 r hr).1]; exact Nat.mod_lt _ (Nat.pow_pos (by omega)))
    (by intro x hx; exact fit' x (List.mem_of_mem_drop (List.mem_reverse.mp hx))) h
  have lt := (lt.resolve_left (by omega)).2
  have inj : (rho.map ro).Nodup := by
    refine List.Nodup.map_on ?_ d1
    intro x hx y hy exy
    have hx := (d2 x hx).1; have hy := (d2 y hy).1
    have g : ∀ r, r < a.length → ro r = rs[a.length-1-r]'(by omega) := fun r hr => by
      simp [ro, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a.length-1-r < rs.length by omega)]
    rw [g x hx, g y hy] at exy
    have := (List.Nodup.getElem_inj_iff nd).mp exy; omega
  have sub : rho.map ro ⊆ rs := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    have := (d2 r hr).1
    simp only [ro]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  obtain ⟨rest, pr⟩ : ∃ l, rs.Perm (rho.map ro ++ l) := by
    obtain ⟨l', p1, s1⟩ := List.subperm_of_subset inj sub
    obtain ⟨m, hm⟩ := s1.exists_perm_append
    exact ⟨m, hm.trans (p1.append_right m)⟩
  refine can (rho.map ro ++ rest) cs' pr.symm pc ?_
  have k1 : keys M (rho.map ro ++ rest) cs' = rho.map (fun r => key cs.length (mask (M (ro r)) cs')) ++ keys M rest cs' := by
    unfold keys; rw [List.map_append, pc.length_eq, List.map_map]; rfl
  have k2 : ∃ v, keys M rs cs = ((a.map (key cs.length)).drop (a.length - rho.length)).reverse ++ v := by
    have : keys M rs cs = (encode M rs cs).map (key cs.length) := by simp [keys, encode]
    rw [this, e, List.map_append, List.map_reverse]
    refine ⟨((a.map (key cs.length)).take (a.length - rho.length)).reverse ++ t.map (key cs.length), ?_⟩
    rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop]
  obtain ⟨v, k2⟩ := k2
  rw [k1, k2]; exact lt _ _

end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
