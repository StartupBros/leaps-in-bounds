import LeapsInBounds.Proofs.Zarankiewicz17.Group
import LeapsInBounds.Proofs.Zarankiewicz17.Search
import LeapsInBounds.Proofs.Zarankiewicz17.Fast

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! Completing a prefix with the grouped search. -/
namespace Karp
open Z17Core.Rect (bits)

/-! ### wide signatures: one bit per field of 64 bits -/

theorem pack_one {w : Nat} (hw : 1 ≤ w) {l : List Nat} (h : ∀ x ∈ l, x < 2) : ∀ {b : Nat}, (pack w l).testBit b = true →
    b % w = 0 ∧ (pack 1 l).testBit (b/w) = true := by
  have p : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by omega) hw
  induction l with
  | nil => intro b h; simp [pack] at h
  | cons x l ih =>
    intro b hb
    have hx := h x (by simp)
    rw [pack, split_bit (by omega)] at hb
    rw [pack, split_bit (show x < 2^1 from hx)]
    split at hb
    · rename_i lt
      have z : b = 0 := by
        apply Nat.eq_zero_of_not_pos; intro pos
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (by have : 2^1 ≤ 2^b := Nat.pow_le_pow_right (by omega) pos; omega))] at hb
        simp at hb
      subst z
      rw [Nat.zero_div, ite_eq_left (by omega)]; exact ⟨Nat.zero_mod _, hb⟩
    · rename_i ge
      obtain ⟨c, rfl⟩ : ∃ c, b = c + w := ⟨b - w, by omega⟩
      rw [Nat.add_sub_cancel] at hb
      obtain ⟨a, b'⟩ := ih (fun y hy => h y (by simp [hy])) hb
      rw [Nat.add_mod_right, Nat.add_div_right _ hw, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_left 1 _)), Nat.add_sub_cancel]
      exact ⟨a, b'⟩

theorem wide {k : Nat} {l N : List Nat} {o : Nat} (hN : N = (List.range k).map (avoid 64 l)) (ho : o = pack 64 (l.map fun _ => 1))
    (x b : Nat) (h : (sigA N x o).testBit b = true) : b % 64 = 0 ∧ (sg4 k l x).testBit (b/64) = true := by
  rw [hN, ho, sp_eq (by decide)] at h
  unfold sg4; rw [sp_eq (by decide)]
  exact pack_one (by decide) (fun y hy => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hy; have := chi_le k T x; omega) h

/-- Field `t` lists the places whose row contains four-set `t`. -/
noncomputable def gJ (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i r => Nat.lor r (Nat.mul (f i) (Nat.pow 2 i)))
theorem gJ_bit {f : Nat → Nat} : ∀ {m : Nat}, (∀ j < m, ∀ b, (f j).testBit b = true → b % 64 = 0) → m ≤ 64 →
    ∀ t i, i < 64 → (gJ f m).testBit (64*t+i) = true → i < m ∧ (f i).testBit (64*t) = true := by
  intro m
  induction m with
  | zero => intro _ _ t i _ h; simp [gJ] at h
  | succ m ih =>
    intro hf lm t i li h
    replace h : (gJ f m ||| f m * 2^m).testBit (64*t+i) = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, b⟩ := ih (fun j hj => hf j (by omega)) (by omega) t i li h
      exact ⟨by omega, b⟩
    · rw [Nat.testBit_mul_two_pow] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨le, h⟩ := h
      have z := hf m (by omega) _ h
      have e : i = m := by omega
      subst e
      rw [Nat.add_sub_cancel] at h
      exact ⟨by omega, h⟩

theorem onOf_mem {f : Nat → Nat} {a : List Nat} {b : Nat} (h : (onOf f a).testBit b = true) : ∃ x ∈ a, (f x).testBit b = true := by
  induction a with
  | nil => simp [onOf] at h
  | cons x a ih =>
    replace h : (onOf f a ||| f x).testBit b = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨y, m, e⟩ := ih h; exact ⟨y, by simp [m], e⟩
    · exact ⟨x, by simp, h⟩

/-! ### compatibility with one more row -/

theorem spread_mul {u : Nat} (hu : u < 2^64) : ∀ (i s b : Nat), (∀ c, s.testBit c = true → c % 64 = 0) → b < 64 →
    (s*u).testBit (64*i+b) = true → s.testBit (64*i) = true ∧ u.testBit b = true := by
  intro i
  induction i with
  | zero =>
    intro s b hs hb h
    have sp : s = s % 2^64 + 2^64 * (s / 2^64) := (Nat.mod_add_div s (2^64)).symm
    have lo : s % 2^64 ≤ 1 := by
      have : s % 2^64 < 2^1 := by
        apply Nat.lt_pow_two_of_testBit; intro j hj
        rw [Nat.testBit_mod_two_pow]
        cases e : s.testBit j with
        | false => simp
        | true => have := hs j e; simp; omega
      omega
    have e : s*u = (s % 2^64)*u + 2^64 * ((s/2^64)*u) := by
      conv => lhs; rw [sp]
      rw [Nat.add_mul, Nat.mul_assoc]
    have l : (s % 2^64)*u < 2^64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right u lo) (by omega)
    rw [e, Nat.mul_zero, Nat.zero_add, split_bit l, ite_eq_left hb] at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp lo with z | z
    · rw [z] at h; simp at h
    · rw [z, Nat.one_mul] at h
      refine ⟨?_, h⟩
      have := Nat.testBit_mod_two_pow s 64 0
      rw [z] at this; simpa using this.symm
  | succ i ih =>
    intro s b hs hb h
    have sp : s = s % 2^64 + 2^64 * (s / 2^64) := (Nat.mod_add_div s (2^64)).symm
    have lo : s % 2^64 ≤ 1 := by
      have : s % 2^64 < 2^1 := by
        apply Nat.lt_pow_two_of_testBit; intro j hj
        rw [Nat.testBit_mod_two_pow]
        cases e : s.testBit j with
        | false => simp
        | true => have := hs j e; simp; omega
      omega
    have e : s*u = (s % 2^64)*u + 2^64 * ((s/2^64)*u) := by
      conv => lhs; rw [sp]
      rw [Nat.add_mul, Nat.mul_assoc]
    have l : (s % 2^64)*u < 2^64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right u lo) (by omega)
    rw [e, split_bit l, ite_eq_right (by omega), show 64*(i+1)+b-64 = 64*i+b by omega] at h
    have sh : ∀ c, (s / 2^64).testBit c = s.testBit (64+c) := fun c => by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    obtain ⟨a, b'⟩ := ih (s/2^64) b (fun c hc => by rw [sh] at hc; have := hs _ hc; omega) hb h
    rw [sh] at a
    exact ⟨by rw [show 64*(i+1) = 64+64*i by omega]; exact a, b'⟩

section
variable (m J : Nat)
/-- Group `t`: the places whose row contains four-set `t`. -/
noncomputable def gr (t : Nat) : Nat := Nat.mod (Nat.shiftRight J (Nat.add 64 (Nat.mul 64 t))) 9223372036854775808
/-- All pairs of places of group `t`. -/
noncomputable def gE (t : Nat) : Nat := Nat.mul (Nat.land (Nat.mul (gr J t) (rep 63 m)) (rep 64 m)) (gr J t)
noncomputable def gO (q4 : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j r => Nat.lor r (fn (q4 j) (gE m J)))
/-- Pairs of places that are compatible with a row whose four-sets are `q4 0, …, q4 14`. -/
noncomputable def gR (q4 : Nat → Nat) : Nat := Nat.mul (Nat.xor (Nat.sub (Nat.pow 2 (Nat.mul 64 m)) 1) (gO m J q4 15)) 18446744073709551616

theorem gE_bit {t i b : Nat} (hm : m ≤ 63) (hi : i < m) (hb : b < 64) (h : (gE m J t).testBit (64*i+b) = true) :
    J.testBit (64+64*t+i) = true ∧ J.testBit (64+64*t+b) = true := by
  have u63 : gr J t < 2^63 := Nat.mod_lt _ (by decide)
  have g : ∀ c, (gr J t).testBit c = true → J.testBit (64+64*t+c) = true := by
    intro c hc
    have hc : ((J >>> (64+64*t)) % 2^63).testBit c = true := hc
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at hc; exact hc.2
  have R : ∀ c, (Nat.land (Nat.mul (gr J t) (rep 63 m)) (rep 64 m)).testBit c = true → c % 64 = 0 ∧ (gr J t).testBit (c/64) = true := by
    intro c hc
    have hc : ((gr J t * rep 63 m) &&& rep 64 m).testBit c = true := hc
    rw [rep_eq (by decide), rep_eq (by decide), Nat.testBit_and, Bool.and_eq_true] at hc
    have a := rep_bit (w := 63) u63 (by decide) m c
    have b := rep_bit (w := 64) (M := 1) (by decide) (by decide) m c
    rw [Nat.one_mul] at b
    rw [a, b] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨_, a2⟩, b1, b2⟩ := hc
    have z : c % 64 = 0 := by
      apply Nat.eq_zero_of_not_pos; intro pos
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by omega) pos))] at b2; simp at b2
    refine ⟨z, ?_⟩
    have : c % 63 = c/64 := by omega
    rw [← this]; exact a2
  obtain ⟨a, b'⟩ := spread_mul (Nat.lt_trans u63 (by decide)) i _ b (fun c hc => (R c hc).1) hb h
  have := (R _ a).2
  rw [Nat.mul_div_cancel_left _ (by decide)] at this
  exact ⟨g _ this, g _ b'⟩

theorem gO_bit {q4 : Nat → Nat} {c : Nat} : ∀ n, (gO m J q4 n).testBit c = true → ∃ j < n, (gE m J (q4 j)).testBit c = true := by
  intro n
  induction n with
  | zero => intro h; simp [gO] at h
  | succ n ih =>
    intro h
    replace h : (gO m J q4 n ||| gE m J (q4 n)).testBit c = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, hj, e⟩ := ih h; exact ⟨j, by omega, e⟩
    · exact ⟨n, by omega, h⟩

theorem gR_spec {q4 : Nat → Nat} (hm : m ≤ 63) : (∃ z, gR m J q4 = 2^64 * z) ∧ ∀ i < m, ∀ b < m,
    (gR m J q4).testBit (64+64*i+b) = true ∨ ∃ j < 15, J.testBit (64+64*(q4 j)+i) = true ∧ J.testBit (64+64*(q4 j)+b) = true := by
  have e : gR m J q4 = 2^64 * ((2^(64*m) - 1) ^^^ gO m J q4 15) := Nat.mul_comm _ _
  refine ⟨⟨_, e⟩, fun i hi b hb => ?_⟩
  cases c : (gO m J q4 15).testBit (64*i+b) with
  | true =>
    obtain ⟨j, hj, h⟩ := gO_bit m J 15 c
    exact Or.inr ⟨j, hj, gE_bit m J hm hi (by omega) h⟩
  | false =>
    left
    have := Nat.mul_le_mul_left 64 (show i+1 ≤ m from hi)
    rw [e, show 64+64*i+b = (64*i+b)+64 by omega, Nat.testBit_two_pow_mul, Nat.add_sub_cancel, Nat.testBit_xor, c, Nat.testBit_two_pow_sub_one]
    simp; omega
end

/-! ### the first candidates -/

/-- Remove the fields below bit `b`. -/
noncomputable def cutS (S T b : Nat) : Nat := Nat.add (Nat.mul (Nat.shiftRight S b) (Nat.pow 2 b)) (Nat.mod T 2305843009213693951)
/-- If the last fixed row is at place `j` of the pool, later rows do not come before it. -/
noncomputable def startS (k B n X lo j S T : Nat) : Nat :=
  cond (cond (Nat.blt j n) (Nat.beq (fld k X (Nat.succ j)) lo) false) (cutS S T (Nat.mul B (Nat.succ j))) S

theorem startS_loc {sg : Nat → Nat} {q k : Nat} {ps : List Nat} {P R H X lo j S T x : Nat} (hp : Holds sg q k ps P R H X) (hq : 60 ≤ q)
    (ord : ps.Pairwise (· < ·)) (ge : ∀ j, ∀ h : j < ps.length, ps[j] = lo → lo ≤ x) (h : ∃ i, Loc q ps S x i) :
    ∃ i, Loc q ps (startS k (q+1) ps.length X lo j S T) x i := by
  obtain ⟨i, hi, e, hb⟩ := h
  refine ⟨i, hi, e, ?_⟩
  unfold startS
  cases c : cond (Nat.blt j ps.length) (Nat.beq (fld k X (Nat.succ j)) lo) false with
  | false => exact hb
  | true =>
    rw [Bool.cond_true]
    obtain ⟨c1, c2⟩ := cond_and c
    have lj : j < ps.length := Nat.le_of_ble_eq_true c1
    have c2 : fld k X (j+1) = lo := Nat.eq_of_beq_eq_true c2
    have c2 : ps[j] = lo := (hp.cell lj).symm.trans c2
    have le := ge j lj c2
    have ij : j ≤ i := by
      apply Nat.le_of_not_lt; intro lt
      have := List.pairwise_iff_getElem.mp ord i j hi lj lt; omega
    have m := Nat.mul_le_mul_left (q+1) (Nat.succ_le_succ ij)
    simp only [Nat.succ_eq_add_one] at m
    show ((S >>> ((q+1)*(j+1))) * 2^((q+1)*(j+1)) + T % 2305843009213693951).testBit _ = true
    have b61 : 61 ≤ (q+1)*(j+1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (q+1) (by omega : 0 < j+1))
    have sl : T % 2305843009213693951 < 2^((q+1)*(j+1)) :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_trans (by decide : _ ≤ 2^61) (Nat.pow_le_pow_right (by omega) b61))
    rw [Nat.add_comm, Nat.mul_comm (S >>> _), split_bit sl, ite_eq_right (by omega), Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega)]
    exact hb

section
variable (q P R H on tw : Nat)
/-- Places that are compatible with the prefix and the row at place `i`. -/
noncomputable def pn (i : Nat) : Nat := av q P R H (Nat.lor tw (Nat.land on (fld (Nat.succ q) P i)))
end

/-- Evaluate a number before substituting it in a list. -/
noncomputable def fl (x : Nat) (f : Nat → List Nat) : List Nat := Nat.rec (motive := fun _ => List Nat) List.nil (fun p _ => f p) (Nat.succ x)
/-- `rowsOf` with evaluated rows, so that the kernel can reuse their signatures. -/
noncomputable def rowsG (k X : Nat) (a : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) a (fun i _ r => fl (fld k X i) fun x => List.cons x r)
theorem rowsG_eq (k X : Nat) (a : List Nat) : ∀ js, rowsG k X a js = rowsOf k X a js := by
  intro js
  induction js with
  | nil => rfl
  | cons i js ih => show fld k X i :: rowsG k X a js = fld k X i :: rowsOf k X a js; rw [ih]

/-- All completions of a prefix by rows of size at most 6. `wd` gives wide signatures, `st` the place of a row of size 6. -/
noncomputable def lightG (sg wd : Nat → Nat) (q4 : Nat → Nat → Nat) (k q B G : Nat) (fd tx st : Nat → Nat) (ts : List Nat) (need : Nat) (leaf : Nat → List Nat → Bool)
    (six : Pool) (rest : List Pool) (code : Nat) : Bool :=
  dec k 17 code fun a => force (wt k a) fun w => force (Nat.sub 16 a.length) fun L =>
    cond (Nat.ble need (Nat.add w (Nat.mul 6 L)))
      (force (onOf sg a) fun on => force (twOf sg a) fun tw =>
       force (Nat.sub (Nat.add w (Nat.mul 6 L)) need) fun d =>
       force (startS k B six.n six.X (a.headD 0) (st (a.headD 0)) (next six.P six.R six.H tw (Nat.mul B (Nat.succ six.n))) tw) fun S =>
       repack B G fd k (2^k) six.n six.P six.X (fun m P R X => force (Nat.mul R (2^q)) fun H => cond (Nat.blt m 63)
          (fb (bld 64 (pn q P R H on tw) m) fun D => cond (Nat.beq (Nat.land D (diag m)) 0)
            (fb (tag64 (gJ (fun i => fn (fld k X i) wd) m)) fun J => fb (tag64 (onOf wd a)) fun O =>
              gst m q J tx (fun w => fn (fld k X w) fun x => gR m J (q4 x)) (fun i => fn (fld k X i) wd) (Nat.add m 2) d ts (fun js => leaf d (rowsG k X a js))
                (fun L js => stages k B G fd leaf rest d L (onOf sg (rowsG k X a js)) (twOf sg (rowsG k X a js)) (rowsG k X a js))
                L (Nat.sub (Nat.pow 2 m) 1) D O List.nil) false) false) (Nat.add six.n 2) S 0 0 0 0) true

theorem lightG_sound {sg wd : Nat → Nat} {k q : Nat} (hq : 63 ≤ q) (hk : 1 ≤ k)
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l)
    (small : ∀ {l}, Q l → ∀ x ∈ l, sg x < 2^q ∧ x < 2^k)
    (hwd : ∀ x b, (wd x).testBit b = true → b % 64 = 0 ∧ (sg x).testBit (b/64) = true)
    {q4 : Nat → Nat → Nat} (hq4 : ∀ x, x < 2^k → bits k x = 6 → ∀ j < 15, (sg x).testBit (q4 x j) = true)
    {fd tx st : Nat → Nat} {ts : List Nat} {need : Nat} {leaf : Nat → List Nat → Bool}
    (hleaf : ∀ d a, wt k a = need + d → leaf d a = true → Q a → False)
    {six : Pool} {rest : List Pool} (ord : ∀ ps : List Nat, Holds sg q k ps six.P six.R six.H six.X → ps.length = six.n → ps.Pairwise (· < ·)) (ch : Chain sg q k (six::rest) 0) (a t : List Nat)
    (h : lightG sg wd q4 k q (q+1) (2^(q+1)) fd tx st ts need leaf six rest (codeOf k a) = true)
    (len : a.length + t.length = 16) (hQ : Q (a ++ t)) (le6 : ∀ x ∈ t, bits k x ≤ 6)
    (hw : need ≤ wt k a + wt k t) (ge : ∀ x ∈ a.head?, bits k x = 6 → ∀ y ∈ t, bits k y = 6 → x ≤ y) : False := by
  have h := dec_sound hk 17 a _ (fun x hx => (small hQ x (by simp [hx])).2) h
  simp only [force_eq] at h
  obtain ⟨⟨ps, hp, hn, hs, hc⟩, ch⟩ := ch
  have L : Nat.sub 16 a.length = t.length := by show 16 - a.length = _; omega
  have bound : ∀ t : List Nat, (∀ x ∈ t, bits k x ≤ 6) → wt k t ≤ 6*t.length := by
    intro t ht
    induction t with
    | nil => simp [wt]
    | cons x t ih =>
      have a := ih (fun y hy => ht y (by simp [hy]))
      have b := ht x (by simp)
      simp only [wt, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at a ⊢; omega
  have b := bound t le6
  have le : need ≤ wt k a + 6*t.length := by omega
  rw [L, show Nat.ble need (Nat.add (wt k a) (Nat.mul 6 t.length)) = true from Nat.ble_eq_true_of_le le,
    Bool.cond_true] at h
  have sm : ∀ {l}, Q l → ∀ x ∈ l, sg x < 2^q := fun hQ x hx => (small hQ x hx).1
  have lt := twOf_lt sg a (q := q) fun z hz => sm hQ z (List.mem_append_left _ hz)
  rw [hn] at h
  obtain ⟨l, _, h2, h3, h4⟩ := repack_sound hp _ _ [] (by simp) h
  obtain ⟨hm, h4⟩ := cond_and h4
  have hm63 : l.length < 63 := Nat.le_of_ble_eq_true hm
  have hm : l.length < q := by omega
  rw [fb_eq] at h4
  obtain ⟨hd, h4⟩ := cond_and h4
  rw [fb_eq, fb_eq] at h4
  have hd := Nat.eq_of_beq_eq_true hd
  have hH : Nat.mul (ones (q+1) l.length) (2^q) = ones (q+1) l.length * 2^q := rfl
  rw [hH] at h4
  have fit : ∀ x ∈ l.map sg, x < 2^q := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hp.sig y (h2 y hy)
  have G : ∀ i (hi : i < l.length), fld (Nat.succ q) (pack (q+1) (l.map sg)) i = sg l[i] := by
    intro i hi
    have := fld_pack (B := q+1) (l := l.map sg) (fun x hx => Nat.lt_trans (fit x hx) (Nat.pow_lt_pow_right (by omega) (by omega))) i (by simpa using hi)
    simpa using this
  have rw1 : ∀ js : List Nat, (∀ j ∈ js, j < l.length) → rowsOf k (pack k l) a js = js.map (fun i => l.getD i 0) ++ a := by
    intro js
    induction js with
    | nil => intro _; rfl
    | cons j js ih =>
      intro hj
      have hl := hj j (by simp)
      show fld k (pack k l) j :: rowsOf k (pack k l) a js = _
      rw [ih fun i hi => hj i (by simp [hi]), fld_pack (fun x hx => hp.fit x (h2 x hx)) j hl]
      simp [List.getD_eq_getElem?_getD, hl]
  have lm : (l.map sg).length = l.length := by simp
  have avb := fun (T : Nat) (hT : T < 2^q) (i : Nat) (hi : i < l.length) (z : sg l[i] &&& T = 0) =>
    av_bit (q := q) (l := l.map sg) (by simpa using hm) fit hT (i := i) (by simpa using hi) (by simpa using z)
  have avl := fun T => av_lt (q := q) (l := l.map sg) (by simpa using hm) T
  simp only [lm] at avb avl
  have le' : need + (wt k a + 6*t.length - need) = wt k a + 6*t.length := by omega
  have o : onOf sg a < 2^q := onOf_lt sg a fun z hz => sm hQ z (List.mem_append_left _ hz)
  have pos : 0 < 2^l.length := Nat.pow_pos (by omega)
  have p64 : 2^l.length < 2^64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have B0 := bld_spec (m := 64) (f := pn q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) (onOf sg a) (twOf sg a)) l.length
    (fun i _ => Nat.lt_trans (avl _) p64)
  have pmb : ∀ i (hi : i < l.length) b (hb : b < l.length), sg l[b] &&& twOf sg (l[i]::a) = 0 →
      (bld 64 (pn q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) (onOf sg a) (twOf sg a)) l.length).testBit (64+64*i+b) = true := by
    intro i hi b hb z
    obtain ⟨_, _, a3⟩ := B0
    refine (a3 i hi b (by omega)).trans ?_
    show (av q _ _ _ (Nat.lor _ (Nat.land _ (fld (Nat.succ q) _ i)))).testBit b = true
    rw [G i hi]
    have T : Nat.lor (twOf sg a) (Nat.land (onOf sg a) (sg l[i])) < 2^q :=
      Nat.or_lt_two_pow lt (Nat.lt_of_le_of_lt Nat.and_le_left o)
    exact avb _ T b hb z
  have gb : ∀ t i (hi : i < l.length), (tag64 (gJ (fun i => fn (fld k (pack k l) i) wd) l.length)).testBit (64+64*t+i) = true → (sg l[i]).testBit t = true := by
    intro t i hi b
    have cl : fld k (pack k l) i = l[i] := fld_pack (fun x hx => hp.fit x (h2 x hx)) i hi
    rw [Nat.add_assoc, tag64_bit] at b
    have := (gJ_bit (fun j _ b h => (hwd _ b h).1) (by omega) t i (by omega) b).2
    have := (hwd _ _ this).2
    rw [cl, Nat.mul_div_cancel_left _ (by decide)] at this; exact this
  refine gst_sound (sg := sg) (k := k) (ps := l) (a0 := a) (need := need) perm tri
    (late := fun x => x < 2^k ∧ bits k x + 0 + 1 ≤ 6) hm63 ?_ ?_ ?_ ?_ (fun x hx => by have := hs x (h2 x hx); omega) (fun x hx => by have := hx.2; omega)
    ?_ ?_ _ _ _ _ [] (by simp) (by show 2^l.length - 1 < _; omega) ?_ ?_ ?_ h4 t rfl (by simpa using hQ) ?_ (by simpa using hw)
  · intro i hi z
    have a1 := pmb i hi i hi z
    have b : (diag l.length).testBit (64+64*i+i) = true := by
      refine (bld_spec (m := 64) (f := Nat.pow 2) l.length (fun j hj => Nat.lt_trans (Nat.pow_lt_pow_right (by omega) hj) p64)).2.2 i hi i (by omega) |>.trans ?_
      exact Nat.testBit_two_pow_self
    have c := congrArg (fun x => Nat.testBit x (64+64*i+i)) hd
    have c : ((bld 64 (pn q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) (onOf sg a) (twOf sg a)) l.length) &&& diag l.length).testBit (64+64*i+i) = Nat.testBit 0 (64+64*i+i) := c
    rw [Nat.testBit_and, a1, b] at c; simp at c
  · intro w hl
    have cl : fld k (pack k l) w = l[w] := fld_pack (fun x hx => hp.fit x (h2 x hx)) w hl
    have mw := h2 _ (List.getElem_mem hl)
    obtain ⟨a2, a3⟩ := gR_spec l.length (tag64 (gJ (fun i => fn (fld k (pack k l) i) wd) l.length)) (q4 := q4 (fld k (pack k l) w)) (by omega)
    refine ⟨a2, fun i hi b hb z => ?_⟩
    rcases a3 i hi b hb with h | ⟨j, hj, h1, h2'⟩
    · exact h
    · have b1 := gb _ i hi h1
      have b2 := gb _ b hb h2'
      have b3 := hq4 l[w] (hp.fit _ mw) (by have := hs _ mw; omega) j hj
      rw [cl] at b1 b2
      have t := congrArg (fun v => Nat.testBit v (q4 l[w] j)) z
      simp only [Nat.testBit_and, Nat.zero_testBit, b1, b2, b3] at t
      simp at t
  · intro t i hi b; exact gb t i hi b
  · intro i hi t b
    have cl : fld k (pack k l) i = l[i] := fld_pack (fun x hx => hp.fit x (h2 x hx)) i hi
    have := (hwd _ _ b).2
    rw [cl, Nat.mul_div_cancel_left _ (by decide)] at this; exact this
  · intro js hjs w h
    rw [rowsG_eq, rw1 js hjs] at h
    exact hleaf _ _ w h
  · intro L' js hjs le1 w' h' t' len' hQ' late' hw'
    rw [rowsG_eq, rw1 js hjs] at h'
    exact stages_sound (by omega) perm tri sm hleaf rest 0 _ L' _ ch le1 (by omega) h' t' len' hQ' late' hw'
  · intro i hi b hb z _; exact pmb i hi b hb z
  · intro t b
    rw [tag64_bit] at b
    obtain ⟨x, hx, e⟩ := onOf_mem b
    have := (hwd _ _ e).2
    rw [Nat.mul_div_cancel_left _ (by decide)] at this; exact ⟨x, by simpa using hx, this⟩
  · show wt k a + 6*t.length = need + (wt k a + 6*t.length - need); omega
  · intro x hx
    have b := le6 x hx
    have f := (small hQ x (List.mem_append_right _ hx)).2
    by_cases eq : bits k x = 6
    · left
      have z := disjoint_two sg (tri hQ) hx
      obtain ⟨i, hi⟩ := startS_loc (lo := a.headD 0) (j := st (a.headD 0)) (T := twOf sg a) hp (by omega) (ord ps hp hn.symm) (by
        intro j hj e
        have s := hs ps[j] (List.getElem_mem hj)
        cases a with
        | nil => exact Nat.zero_le _
        | cons y a => exact ge y rfl (by rw [e] at s; exact s) x hx eq) (hp.start (by omega) lt (hc x f eq) z)
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (h3 x i hi)
      refine ⟨j, hj, e, ?_⟩
      show (2^l.length - 1).testBit j = true
      rw [Nat.testBit_two_pow_sub_one]; simpa using hj
    · right; exact ⟨f, by omega⟩


end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
