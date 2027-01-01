import LeapsInBounds.Statements.Schur
import Mathlib.Logic.Equiv.Basic

/-!
# Four colors: a checker for refutation certificates of (weak) Schur colorings

Numbers `1, …, T - 1` are colored with four colors, without `x + y = z` in one color (`x ≠ y` in the
weak case `w = false`; see `Good`). For each color the state keeps as bits of a natural number the
members `s`, the reversed members `r` (bit `T - y` for `y`) and forbidden numbers `f`.

A certificate is a list of numbers `v`, in preorder, packed `9` bits each into natural numbers.
`v = x < 68`: `x` has no color yet; for each color in which `x` is not forbidden, a refutation of the
state with `x` added follows. `v = x + 68 (e + 1)`: a refutation of the state with `x` in color `e`
follows, then one of the state where `e` is forbidden for `x`. `go` checks this; `go_sound` proves it.
The kernel only runs `go` (plain recursors and GMP operations on literals). Where the certificates
come from does not matter.

By symmetry of the colors, the starts `cubes w T n` (colorings of `1, …, n`, a new color only as the
first unused one) suffice: `cover`.
-/

namespace LeapsInBounds.Proofs.SchurFour

/-- `true` in `w` means the strict version, where `x = y` also counts. -/
def Good (w : Bool) (T : ℕ) (c : ℕ → Fin 4) : Prop :=
  ∀ x y, 0 < x → 0 < y → (w = false → x ≠ y) → x + y < T → c x = c y → c (x + y) = c x → False

structure Col where
  s : ℕ
  r : ℕ
  f : ℕ
  deriving DecidableEq

def bit (x : ℕ) : ℕ := Nat.shiftLeft 1 x

noncomputable section

/-- Add `x` to a color. -/
def put (w : Bool) (T : ℕ) (k : Col) (x : ℕ) : Col :=
  ⟨Nat.lor k.s (bit x), Nat.lor k.r (bit (Nat.sub T x)),
    Bool.rec (motive := fun _ => ℕ)
      (Nat.lor k.f (Nat.lor (Nat.lor (Nat.shiftLeft k.s x) (Nat.shiftRight k.s x))
        (Nat.shiftRight k.r (Nat.sub T x))))
      (Nat.lor k.f (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor k.s (bit x)) x) (Nat.shiftRight k.s x))
        (Nat.lor (Nat.shiftRight k.r (Nat.sub T x))
          (Bool.rec (motive := fun _ => ℕ) 0 (bit (Nat.div x 2)) (Nat.beq (Nat.mod x 2) 0)))))
      w⟩

/-- Forbid `x` for a color. -/
def ban (k : Col) (x : ℕ) : Col := ⟨k.s, k.r, Nat.lor k.f (bit x)⟩

def has (a x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight a x) 1) 1

abbrev K := ℕ → List ℕ → Bool
abbrev G := Col → Col → Col → Col → ℕ → List ℕ → K → Bool

/-- Take the next number off the certificate. -/
def read (cur : ℕ) (rest : List ℕ) (k : ℕ → ℕ → List ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (k (Nat.land cur 511) (Nat.shiftRight cur 9) rest)
    (List.rec (motive := fun _ => Bool) false
      (fun a rest _ => k (Nat.land a 511) (Nat.shiftRight a 9) rest) rest)
    (Nat.beq cur 0)

/-- One color of a branch: nothing to do if `t`, else `run`. -/
def one (t : Bool) (run : ℕ → List ℕ → K → Bool) (k : K) : K := fun cur rest =>
  Bool.rec (motive := fun _ => Bool) (run cur rest k) (k cur rest) t

def branch (w : Bool) (T : ℕ) (g : G) (a b c d : Col) (x cur : ℕ) (rest : List ℕ) (k : K) : Bool :=
  one (has a.f x) (g (put w T a x) b c d)
    (one (has b.f x) (g a (put w T b x) c d)
      (one (has c.f x) (g a b (put w T c x) d)
        (one (has d.f x) (g a b c (put w T d x)) k))) cur rest

def fails (w : Bool) (T : ℕ) (g : G) (a b c d : Col) (x e cur : ℕ) (rest : List ℕ) (k : K) : Bool :=
  match e with
  | 0 => g (put w T a x) b c d cur rest fun cur rest => g (ban a x) b c d cur rest k
  | 1 => g a (put w T b x) c d cur rest fun cur rest => g a (ban b x) c d cur rest k
  | 2 => g a b (put w T c x) d cur rest fun cur rest => g a b (ban c x) d cur rest k
  | _ => g a b c (put w T d x) cur rest fun cur rest => g a b c (ban d x) cur rest k

def node (w : Bool) (T : ℕ) (g : G) (a b c d : Col) (x q cur : ℕ) (rest : List ℕ) (k : K) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (fails w T g a b c d x (Nat.sub q 1) cur rest k)
          (branch w T g a b c d x cur rest k) (Nat.beq q 0))
        false (has (Nat.lor (Nat.lor a.s b.s) (Nat.lor c.s d.s)) x))
      (Nat.ble (Nat.succ x) T))
    (Nat.ble 1 x)

def go (w : Bool) (T fuel : ℕ) : G :=
  Nat.rec (motive := fun _ => G) (fun _ _ _ _ _ _ _ => false)
    (fun _ g a b c d cur rest k =>
      read cur rest fun v cur rest =>
        node w T g a b c d (Nat.mod v 68) (Nat.div v 68) cur rest k)
    fuel

/-! ### Soundness -/

lemma tb_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma tb_bit (x i : ℕ) : (bit x).testBit i = true ↔ x = i := by
  have : bit x = 2 ^ x := Nat.one_shiftLeft x
  rw [this, Nat.testBit_two_pow, decide_eq_true_iff]

lemma tb_shl (a x i : ℕ) : (Nat.shiftLeft a x).testBit i = true ↔ x ≤ i ∧ a.testBit (i - x) = true := by
  change (a <<< x).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]

lemma tb_shr (a x i : ℕ) : (Nat.shiftRight a x).testBit i = a.testBit (x + i) := by
  change (a >>> x).testBit i = _
  rw [Nat.testBit_shiftRight]

lemma has_eq (a x : ℕ) : has a x = a.testBit x := by
  have h1 : Nat.land (Nat.shiftRight a x) 1 = a / 2 ^ x % 2 := by
    change (a >>> x) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [has, h1, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ x) with h | h <;> rw [h] <;> rfl

/-- The sets of color `e` are right for the coloring `c`. -/
structure Inv (T : ℕ) (c : ℕ → Fin 4) (e : Fin 4) (k : Col) : Prop where
  hs : ∀ x, k.s.testBit x = true → 0 < x ∧ x < T ∧ c x = e
  hr : ∀ j, k.r.testBit j = true → ∃ y, y + j = T ∧ k.s.testBit y = true
  hf : ∀ z, k.f.testBit z = true → 0 < z → z < T → k.s.testBit z = false → c z ≠ e

lemma inv_zero (T : ℕ) (c : ℕ → Fin 4) (e : Fin 4) : Inv T c e ⟨0, 0, 0⟩ :=
  ⟨fun x h => by simp at h, fun j h => by simp at h, fun z h => by simp at h⟩

lemma inv_ban {T : ℕ} {c : ℕ → Fin 4} {e : Fin 4} {k : Col} {x : ℕ} (h : Inv T c e k)
    (hx : c x ≠ e) : Inv T c e (ban k x) := by
  refine ⟨h.hs, h.hr, fun z hz h0 h1 h2 => ?_⟩
  simp only [ban, tb_lor, Bool.or_eq_true, tb_bit] at hz
  rcases hz with hz | rfl
  · exact h.hf z hz h0 h1 h2
  · exact hx

lemma inv_put {w : Bool} {T : ℕ} {c : ℕ → Fin 4} {e : Fin 4} {k : Col} {x : ℕ} (hg : Good w T c)
    (h : Inv T c e k) (x0 : 0 < x) (x1 : x < T) (hxs : k.s.testBit x = false) (hx : c x = e) : Inv T c e (put w T k x) := by
  have hs' : ∀ y, (Nat.lor k.s (bit x)).testBit y = true → 0 < y ∧ y < T ∧ c y = e := by
    intro y hy
    rw [tb_lor, Bool.or_eq_true, tb_bit] at hy
    rcases hy with hy | rfl
    · exact h.hs y hy
    · exact ⟨x0, x1, hx⟩
  refine ⟨hs', ?_, ?_⟩
  · intro j hj
    change (Nat.lor k.r (bit (T - x))).testBit j = true at hj
    rw [tb_lor, Bool.or_eq_true, tb_bit] at hj
    rcases hj with hj | rfl
    · obtain ⟨y, hy, hys⟩ := h.hr j hj
      refine ⟨y, hy, ?_⟩
      change (Nat.lor k.s (bit x)).testBit y = true
      rw [tb_lor, hys, Bool.true_or]
    · refine ⟨x, by omega, ?_⟩
      change (Nat.lor k.s (bit x)).testBit x = true
      rw [tb_lor, (tb_bit x x).2 rfl, Bool.or_true]
  · intro z hz z0 z1 hzs hcz
    change (Nat.lor k.s (bit x)).testBit z = false at hzs
    rw [tb_lor, Bool.or_eq_false_iff] at hzs
    have hzx : z ≠ x := fun he => by
      rw [(tb_bit x z).2 he.symm] at hzs
      exact Bool.noConfusion hzs.2
    -- a sum `x + y = z`
    have sum : ∀ y, x ≤ z → y = z - x → 0 < y → c y = e → (w = false → x ≠ y) → False := by
      intro y hxz hy y0 hy' hne
      have e1 : x + y = z := by omega
      exact hg x y x0 y0 hne (by omega) (by rw [hx, hy']) (by rw [e1, hcz, hx])
    -- a sum `z + x = y`
    have dif : ∀ y, y = x + z → y < T → c y = e → False := by
      intro y hy yT hy'
      have e1 : z + x = y := by omega
      exact hg z x z0 x0 (fun _ => hzx) (by omega) (by rw [hcz, hx]) (by rw [e1, hy', hcz])
    have shr : k.s.testBit (x + z) = true → False := fun hb =>
      dif _ rfl (h.hs _ hb).2.1 (h.hs _ hb).2.2
    -- a sum `y + z = x`
    have rev : k.r.testBit (T - x + z) = true → False := by
      intro hb
      obtain ⟨y, hy, hys⟩ := h.hr _ hb
      obtain ⟨y0, -, hy'⟩ := h.hs _ hys
      have e1 : y + z = x := by omega
      refine hg y z y0 z0 (fun _ hyz => ?_) (by omega) (by rw [hy', hcz]) (by rw [e1, hx, hy'])
      rw [hyz, hzs.1] at hys
      exact Bool.noConfusion hys
    cases w with
    | false =>
      change (Nat.lor k.f (Nat.lor (Nat.lor (Nat.shiftLeft k.s x) (Nat.shiftRight k.s x))
        (Nat.shiftRight k.r (T - x)))).testBit z = true at hz
      simp only [tb_lor, Bool.or_eq_true, tb_shl, tb_shr] at hz
      rcases hz with hz | ((⟨hxz, hb⟩ | hb) | hb)
      · exact h.hf z hz z0 z1 hzs.1 hcz
      · have := h.hs _ hb
        exact sum _ hxz rfl this.1 this.2.2 (fun _ he => by
          rw [← he, hxs] at hb
          exact Bool.noConfusion hb)
      · exact shr hb
      · exact rev hb
    | true =>
      change (Nat.lor k.f (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.lor k.s (bit x)) x)
        (Nat.shiftRight k.s x)) (Nat.lor (Nat.shiftRight k.r (T - x))
          (Bool.rec (motive := fun _ => ℕ) 0 (bit (Nat.div x 2))
            (Nat.beq (Nat.mod x 2) 0))))).testBit z = true at hz
      rw [tb_lor, tb_lor, tb_lor, tb_lor] at hz
      simp only [Bool.or_eq_true, tb_shl, tb_shr] at hz
      rcases hz with hz | ((⟨hxz, hb⟩ | hb) | (hb | hb))
      · exact h.hf z hz z0 z1 hzs.1 hcz
      · have := hs' _ hb
        exact sum _ hxz rfl this.1 this.2.2 (fun he => Bool.noConfusion he)
      · exact shr hb
      · exact rev hb
      · cases hm : Nat.beq (Nat.mod x 2) 0 with
        | false => rw [hm] at hb; simp at hb
        | true =>
          rw [hm] at hb
          change (bit (x / 2)).testBit z = true at hb
          rw [tb_bit] at hb
          have h2 : x % 2 = 0 := Nat.eq_of_beq_eq_true hm
          have e1 : z + z = x := by omega
          exact hg z z z0 z0 (fun he => Bool.noConfusion he) (by omega) rfl (by rw [e1, hx, hcz])

/-! ### The checker is sound -/

lemma read_cont {cur : ℕ} {rest : List ℕ} {k : ℕ → ℕ → List ℕ → Bool} (h : read cur rest k = true) :
    ∃ v cur' rest', k v cur' rest' = true := by
  rw [read] at h
  cases hb : Nat.beq cur 0 <;> rw [hb] at h
  · exact ⟨_, _, _, h⟩
  · cases rest with
    | nil => simp at h
    | cons a rest => exact ⟨_, _, _, h⟩

/-- A run that succeeds has called its continuation. -/
def Calls (run : ℕ → List ℕ → K → Bool) : Prop :=
  ∀ cur rest k, run cur rest k = true → ∃ cur' rest', k cur' rest' = true

lemma one_calls {t : Bool} {run : ℕ → List ℕ → K → Bool} (h : Calls run) : Calls fun cur rest k =>
    one t run k cur rest := by
  intro cur rest k hk
  cases t
  · exact h _ _ _ hk
  · exact ⟨_, _, hk⟩

/-- A refutation of one color, inside the chain of a branch. -/
lemma one_sound {t : Bool} {run : ℕ → List ℕ → K → Bool} {k : K} {cur : ℕ} {rest : List ℕ}
    (hk : one t run k cur rest = true) (h : Calls run)
    (hf : t = false → ∀ cur rest k, run cur rest k = true → False) (ht : t = false) : False := by
  subst ht
  exact hf rfl _ _ _ hk

def Calls4 (g : G) : Prop := ∀ a b c d, Calls (g a b c d)

lemma branch_calls {w : Bool} {T : ℕ} {g : G} (hg : Calls4 g) {a b c d : Col} {x : ℕ} :
    Calls fun cur rest k => branch w T g a b c d x cur rest k := by
  intro cur rest k hk
  obtain ⟨c1, r1, h1⟩ := one_calls (hg _ _ _ _) _ _ _ hk
  obtain ⟨c2, r2, h2⟩ := one_calls (hg _ _ _ _) _ _ _ h1
  obtain ⟨c3, r3, h3⟩ := one_calls (hg _ _ _ _) _ _ _ h2
  exact one_calls (hg _ _ _ _) _ _ _ h3

lemma fails_calls {w : Bool} {T : ℕ} {g : G} (hg : Calls4 g) {a b c d : Col} {x e : ℕ} :
    Calls fun cur rest k => fails w T g a b c d x e cur rest k := by
  intro cur rest k hk
  unfold fails at hk
  split at hk <;>
  · obtain ⟨c1, r1, h1⟩ := hg _ _ _ _ _ _ _ hk
    exact hg _ _ _ _ _ _ _ h1

lemma go_calls (w : Bool) (T : ℕ) : ∀ fuel, Calls4 (go w T fuel)
  | 0 => fun _ _ _ _ _ _ _ h => Bool.noConfusion h
  | fuel + 1 => fun a b c d cur rest k h => by
    obtain ⟨v, cur', rest', h'⟩ := read_cont (cur := cur) (rest := rest)
      (k := fun v cur rest => node w T (go w T fuel) a b c d (Nat.mod v 68) (Nat.div v 68) cur rest k) h
    unfold node at h'
    cases h1 : Nat.ble 1 (Nat.mod v 68) <;> rw [h1] at h'
    · exact Bool.noConfusion h'
    cases h2 : Nat.ble (Nat.succ (Nat.mod v 68)) T <;> rw [h2] at h'
    · exact Bool.noConfusion h'
    cases h3 : has (Nat.lor (Nat.lor a.s b.s) (Nat.lor c.s d.s)) (Nat.mod v 68) <;> rw [h3] at h'
    swap
    · exact Bool.noConfusion h'
    cases h4 : Nat.beq (Nat.div v 68) 0 <;> rw [h4] at h'
    · exact fails_calls (go_calls w T fuel) _ _ _ h'
    · exact branch_calls (go_calls w T fuel) _ _ _ h'

/-- The state is right for the coloring `col`. -/
structure Inv4 (T : ℕ) (col : ℕ → Fin 4) (a b c d : Col) : Prop where
  h0 : Inv T col 0 a
  h1 : Inv T col 1 b
  h2 : Inv T col 2 c
  h3 : Inv T col 3 d

lemma go_sound {w : Bool} {T : ℕ} {col : ℕ → Fin 4} (hg : Good w T col) :
    ∀ fuel a b c d cur rest k, go w T fuel a b c d cur rest k = true → Inv4 T col a b c d → False
  | 0, _, _, _, _, _, _, _, h, _ => Bool.noConfusion h
  | fuel + 1, a, b, c, d, cur, rest, k, h, I => by
    have ih := go_sound hg fuel
    have hc := go_calls w T fuel
    obtain ⟨v, cur', rest', h'⟩ := read_cont (cur := cur) (rest := rest)
      (k := fun v cur rest => node w T (go w T fuel) a b c d (Nat.mod v 68) (Nat.div v 68) cur rest k) h
    unfold node at h'
    generalize Nat.mod v 68 = x at h'
    generalize Nat.div v 68 = q at h'
    cases h1 : Nat.ble 1 x <;> rw [h1] at h'
    · exact Bool.noConfusion h'
    cases h2 : Nat.ble (Nat.succ x) T <;> rw [h2] at h'
    · exact Bool.noConfusion h'
    cases h3 : has (Nat.lor (Nat.lor a.s b.s) (Nat.lor c.s d.s)) x <;> rw [h3] at h'
    swap
    · exact Bool.noConfusion h'
    have x0 : 0 < x := Nat.le_of_ble_eq_true h1
    have x1 : x < T := Nat.le_of_ble_eq_true h2
    rw [has_eq] at h3
    simp only [tb_lor, Bool.or_eq_false_iff] at h3
    obtain ⟨⟨s0, s1⟩, s2, s3⟩ := h3
    -- the color of `x` is not forbidden
    have nf : ∀ (e : Fin 4) (m : Col), Inv T col e m → m.s.testBit x = false → col x = e →
        has m.f x = false := by
      intro e m hm hs he
      rw [has_eq]
      by_contra hb
      exact hm.hf x (by simpa using hb) x0 x1 hs he
    have P : ∀ (e : Fin 4) (m : Col), Inv T col e m → m.s.testBit x = false → col x = e →
        Inv T col e (put w T m x) := fun e m hm hs he => inv_put hg hm x0 x1 hs he
    cases h4 : Nat.beq q 0 <;> rw [h4] at h'
    · change fails w T (go w T fuel) a b c d x (Nat.sub q 1) cur' rest' k = true at h'
      unfold fails at h'
      split at h'
      all_goals
        obtain ⟨c1, r1, h5⟩ := hc _ _ _ _ _ _ _ h'
      · have ne : col x ≠ 0 := fun he =>
          ih _ _ _ _ _ _ _ h' ⟨P 0 a I.h0 s0 he, I.h1, I.h2, I.h3⟩
        exact ih _ _ _ _ _ _ _ h5 ⟨inv_ban I.h0 ne, I.h1, I.h2, I.h3⟩
      · have ne : col x ≠ 1 := fun he =>
          ih _ _ _ _ _ _ _ h' ⟨I.h0, P 1 b I.h1 s1 he, I.h2, I.h3⟩
        exact ih _ _ _ _ _ _ _ h5 ⟨I.h0, inv_ban I.h1 ne, I.h2, I.h3⟩
      · have ne : col x ≠ 2 := fun he =>
          ih _ _ _ _ _ _ _ h' ⟨I.h0, I.h1, P 2 c I.h2 s2 he, I.h3⟩
        exact ih _ _ _ _ _ _ _ h5 ⟨I.h0, I.h1, inv_ban I.h2 ne, I.h3⟩
      · have ne : col x ≠ 3 := fun he =>
          ih _ _ _ _ _ _ _ h' ⟨I.h0, I.h1, I.h2, P 3 d I.h3 s3 he⟩
        exact ih _ _ _ _ _ _ _ h5 ⟨I.h0, I.h1, I.h2, inv_ban I.h3 ne⟩
    · change branch w T (go w T fuel) a b c d x cur' rest' k = true at h'
      unfold branch at h'
      have key : ∀ e : Fin 4, col x = e → False := by
        intro e he
        match e, he with
        | 0, he =>
          exact one_sound h' (hc _ _ _ _)
            (fun _ _ _ _ h => ih _ _ _ _ _ _ _ h ⟨P 0 a I.h0 s0 he, I.h1, I.h2, I.h3⟩)
            (nf 0 a I.h0 s0 he)
        | 1, he =>
          obtain ⟨c1, r1, k1⟩ := one_calls (hc _ _ _ _) _ _ _ h'
          exact one_sound k1 (hc _ _ _ _)
            (fun _ _ _ _ h => ih _ _ _ _ _ _ _ h ⟨I.h0, P 1 b I.h1 s1 he, I.h2, I.h3⟩)
            (nf 1 b I.h1 s1 he)
        | 2, he =>
          obtain ⟨c1, r1, k1⟩ := one_calls (hc _ _ _ _) _ _ _ h'
          obtain ⟨c2, r2, k2⟩ := one_calls (hc _ _ _ _) _ _ _ k1
          exact one_sound k2 (hc _ _ _ _)
            (fun _ _ _ _ h => ih _ _ _ _ _ _ _ h ⟨I.h0, I.h1, P 2 c I.h2 s2 he, I.h3⟩)
            (nf 2 c I.h2 s2 he)
        | 3, he =>
          obtain ⟨c1, r1, k1⟩ := one_calls (hc _ _ _ _) _ _ _ h'
          obtain ⟨c2, r2, k2⟩ := one_calls (hc _ _ _ _) _ _ _ k1
          obtain ⟨c3, r3, k3⟩ := one_calls (hc _ _ _ _) _ _ _ k2
          exact one_sound k3 (hc _ _ _ _)
            (fun _ _ _ _ h => ih _ _ _ _ _ _ _ h ⟨I.h0, I.h1, I.h2, P 3 d I.h3 s3 he⟩)
            (nf 3 d I.h3 s3 he)
      exact key _ rfl

/-! ### The starts -/

structure St where
  a : Col
  b : Col
  c : Col
  d : Col
  deriving DecidableEq

def St.get (s : St) (e : Fin 4) : Col :=
  match e with | 0 => s.a | 1 => s.b | 2 => s.c | 3 => s.d

def St.put (w : Bool) (T : ℕ) (s : St) (e : Fin 4) (x : ℕ) : St :=
  match e with
  | 0 => { s with a := SchurFour.put w T s.a x }
  | 1 => { s with b := SchurFour.put w T s.b x }
  | 2 => { s with c := SchurFour.put w T s.c x }
  | 3 => { s with d := SchurFour.put w T s.d x }

/-- The state after coloring `1, …, q.length`; `q` lists the colors, that of the last number first. -/
def start (w : Bool) (T : ℕ) : List (Fin 4) → St
  | [] => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  | e :: q => (start w T q).put w T e (q.length + 1)

def St.Ok (T : ℕ) (col : ℕ → Fin 4) (s : St) : Prop := ∀ e, Inv T col e (s.get e)

/-- No good coloring agrees with the state `s`. -/
def RefutedS (w : Bool) (T : ℕ) (s : St) : Prop := ∀ col, Good w T col → s.Ok T col → False

/-- No good coloring agrees with the start `q`. -/
def Refuted (w : Bool) (T : ℕ) (q : List (Fin 4)) : Prop := RefutedS w T (start w T q)

def check (w : Bool) (T : ℕ) (s : St) (cert : List ℕ) : Bool :=
  go w T 400 s.a s.b s.c s.d 0 cert fun _ _ => true

theorem refuted_of_check {w : Bool} {T : ℕ} {s : St} {cert : List ℕ}
    (h : check w T s cert = true) : RefutedS w T s := fun _ hg ok =>
  go_sound hg _ _ _ _ _ _ _ _ h ⟨ok 0, ok 1, ok 2, ok 3⟩

/-! ### Cutting a long certificate into several theorems -/

/-- Forbid color `e` for `x`. -/
def St.ban (s : St) (e : Fin 4) (x : ℕ) : St :=
  match e with
  | 0 => { s with a := SchurFour.ban s.a x }
  | 1 => { s with b := SchurFour.ban s.b x }
  | 2 => { s with c := SchurFour.ban s.c x }
  | 3 => { s with d := SchurFour.ban s.d x }

/-- `x` is one of `1, …, T - 1` and has no color. -/
def free (T : ℕ) (s : St) (x : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble (Nat.succ x) T &&
    !has (Nat.lor (Nat.lor s.a.s s.b.s) (Nat.lor s.c.s s.d.s)) x

lemma free_spec {T : ℕ} {s : St} {x : ℕ} (h : free T s x = true) :
    0 < x ∧ x < T ∧ ∀ e, (s.get e).s.testBit x = false := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [has_eq] at h3
  simp only [tb_lor, Bool.or_eq_false_iff] at h3
  obtain ⟨⟨s0, s1⟩, s2, s3⟩ := h3
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, fun e => ?_⟩
  match e with
  | 0 => exact s0
  | 1 => exact s1
  | 2 => exact s2
  | 3 => exact s3

lemma put_get (w : Bool) (T : ℕ) (s : St) (e i : Fin 4) (x : ℕ) :
    (s.put w T e x).get i = if i = e then SchurFour.put w T (s.get e) x else s.get i := by
  match e, i with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

lemma ban_get (s : St) (e i : Fin 4) (x : ℕ) :
    (s.ban e x).get i = if i = e then SchurFour.ban (s.get e) x else s.get i := by
  match e, i with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

lemma ok_put {w : Bool} {T : ℕ} {s : St} {col : ℕ → Fin 4} {e : Fin 4} {x : ℕ} (hg : Good w T col)
    (ok : s.Ok T col) (x0 : 0 < x) (x1 : x < T) (hx : (s.get e).s.testBit x = false)
    (he : col x = e) : (s.put w T e x).Ok T col := by
  intro i
  rw [put_get]
  split_ifs with hi
  · subst hi
    exact inv_put hg (ok i) x0 x1 hx he
  · exact ok i

theorem ref_branch {w : Bool} {T : ℕ} {s : St} {x : ℕ} (h : free T s x = true)
    (h0 : has (s.get 0).f x = true ∨ RefutedS w T (s.put w T 0 x))
    (h1 : has (s.get 1).f x = true ∨ RefutedS w T (s.put w T 1 x))
    (h2 : has (s.get 2).f x = true ∨ RefutedS w T (s.put w T 2 x))
    (h3 : has (s.get 3).f x = true ∨ RefutedS w T (s.put w T 3 x)) : RefutedS w T s := by
  intro col hg ok
  obtain ⟨x0, x1, hx⟩ := free_spec h
  have key : ∀ e, col x = e → (has (s.get e).f x = true ∨ RefutedS w T (s.put w T e x)) → False := by
    intro e he hh
    rcases hh with hf | hr
    · rw [has_eq] at hf
      exact (ok e).hf x hf x0 x1 (hx e) he
    · exact hr col hg (ok_put hg ok x0 x1 (hx e) he)
  have : ∀ e : Fin 4, col x = e → False := fun e he => by
    match e, he with
    | 0, he => exact key 0 he h0
    | 1, he => exact key 1 he h1
    | 2, he => exact key 2 he h2
    | 3, he => exact key 3 he h3
  exact this _ rfl

theorem ref_fail {w : Bool} {T : ℕ} {s : St} {e : Fin 4} {x : ℕ} (h : free T s x = true)
    (h1 : RefutedS w T (s.put w T e x)) (h2 : RefutedS w T (s.ban e x)) : RefutedS w T s := by
  intro col hg ok
  obtain ⟨x0, x1, hx⟩ := free_spec h
  by_cases he : col x = e
  · exact h1 col hg (ok_put hg ok x0 x1 (hx e) he)
  · refine h2 col hg (fun i => ?_)
    rw [ban_get]
    split_ifs with hi
    · subst hi
      exact inv_ban (ok i) he
    · exact ok i

/-- Color `e` need not be tried for `x`: forbidden, or unused like the one before it. -/
def skip (s : St) (x : ℕ) (e : Fin 4) : Bool :=
  has (s.get e).f x ||
    (decide (e.val ≠ 0) && decide (s.get e = ⟨0, 0, 0⟩) && decide (s.get (e - 1) = ⟨0, 0, 0⟩))

/-- The starts of length `n` up to the names of the colors. -/
def cubes (w : Bool) (T : ℕ) : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | n + 1 => (cubes w T n).flatMap fun q =>
      ([0, 1, 2, 3].filter fun e => !skip (start w T q) (n + 1) e).map (· :: q)

lemma length_of_mem {w : Bool} {T : ℕ} : ∀ {n q}, q ∈ cubes w T n → q.length = n
  | 0, q, h => by simp_all [cubes]
  | n + 1, q, h => by
    simp only [cubes, List.mem_flatMap, List.mem_map] at h
    obtain ⟨p, hp, e, _, rfl⟩ := h
    rw [List.length_cons, length_of_mem hp]

/-- Only `1, …, q.length` are members. -/
lemma start_le (w : Bool) (T : ℕ) : ∀ (q : List (Fin 4)) (e : Fin 4) (z : ℕ),
    ((start w T q).get e).s.testBit z = true → z ≤ q.length
  | [], e, z, h => by
    have : (start w T []).get e = ⟨0, 0, 0⟩ := by
      match e with
      | 0 | 1 | 2 | 3 => rfl
    rw [this] at h
    simp at h
  | a :: q, e, z, h => by
    rw [start, put_get] at h
    rw [List.length_cons]
    split_ifs at h
    · change (Nat.lor _ (bit (q.length + 1))).testBit z = true at h
      rw [tb_lor, Bool.or_eq_true, tb_bit] at h
      rcases h with h | h
      · exact Nat.le_succ_of_le (start_le w T q _ z h)
      · omega
    · exact Nat.le_succ_of_le (start_le w T q _ z h)

lemma split {w : Bool} {T n : ℕ} {q : List (Fin 4)} (hq : q ∈ cubes w T n) (hn : n + 1 < T)
    (h : ∀ p ∈ cubes w T (n + 1), Refuted w T p) : Refuted w T q := by
  have len := length_of_mem hq
  have none : ∀ e, ((start w T q).get e).s.testBit (n + 1) = false := fun e => by
    by_contra hb
    have := start_le w T q e (n + 1) (by simpa using hb)
    omega
  have key : ∀ (m : ℕ) (e : Fin 4), e.val = m → ∀ col, Good w T col → (start w T q).Ok T col →
      col (n + 1) = e → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro e hm col hg ok he
      cases hs : skip (start w T q) (n + 1) e with
      | false =>
        have mem : e :: q ∈ cubes w T (n + 1) := by
          simp only [cubes, List.mem_flatMap, List.mem_map, List.mem_filter]
          refine ⟨q, hq, e, ⟨?_, by simp [hs]⟩, rfl⟩
          match e with
          | 0 | 1 | 2 | 3 => simp
        refine h _ mem col hg ?_
        rw [start, len]
        exact ok_put hg ok (Nat.succ_pos n) hn (none e) he
      | true =>
        rw [skip, Bool.or_eq_true] at hs
        rcases hs with hf | hd
        · rw [has_eq] at hf
          exact (ok e).hf _ hf (Nat.succ_pos n) hn (none e) he
        · simp only [Bool.and_eq_true, decide_eq_true_iff] at hd
          obtain ⟨⟨h0, h1⟩, h2⟩ := hd
          -- swap the colors `e` and `e - 1`, both unused
          let σ : Equiv.Perm (Fin 4) := Equiv.swap e (e - 1)
          have hg' : Good w T (fun y => σ (col y)) := fun x y x0 y0 ne lt e1 e2 =>
            hg x y x0 y0 ne lt (σ.injective e1) (σ.injective e2)
          have ok' : (start w T q).Ok T (fun y => σ (col y)) := by
            intro i
            by_cases hi : i = e
            · rw [hi, h1]; exact inv_zero _ _ _
            by_cases hi' : i = e - 1
            · rw [hi', h2]; exact inv_zero _ _ _
            have fix : ∀ y, col y = i → σ (col y) = i := fun y hy => by
              rw [hy]; exact Equiv.swap_apply_of_ne_of_ne hi hi'
            have o := ok i
            refine ⟨fun x hx => ⟨(o.hs x hx).1, (o.hs x hx).2.1, fix _ (o.hs x hx).2.2⟩, o.hr, fun z hz z0 z1 zs hc => ?_⟩
            refine o.hf z hz z0 z1 zs (σ.injective ?_)
            change σ (col z) = σ i
            rw [hc]; exact (Equiv.swap_apply_of_ne_of_ne hi hi').symm
          have lt : (e - 1).val < m := by
            rw [← hm]
            match e, h0 with
            | 0, h => exact absurd rfl h
            | 1, _ | 2, _ | 3, _ => decide
          exact ih _ lt (e - 1) rfl _ hg' ok' (by simp only [he]; exact Equiv.swap_apply_left _ _)
  exact fun col hg ok => key _ _ rfl col hg ok rfl

/-- The starts of any one length suffice. -/
theorem cover {w : Bool} {T : ℕ} : ∀ {n : ℕ}, n < T → (∀ q ∈ cubes w T n, Refuted w T q) →
    Refuted w T []
  | 0, _, h => h [] (by simp [cubes])
  | _ + 1, hn, h => cover (Nat.lt_of_succ_lt hn) fun _ hq => split hq hn h

lemma Refuted.good_false {w : Bool} {T : ℕ} (h : Refuted w T []) {col : ℕ → Fin 4}
    (hg : Good w T col) : False := by
  refine h col hg (fun e => ?_)
  match e with
  | 0 | 1 | 2 | 3 => exact inv_zero _ _ _

theorem weakUpperBound {n : ℕ} (h : Refuted false (n + 2) []) : Schur.WeakUpperBound 4 n := by
  intro c
  by_contra hc
  refine h.good_false (col := c) fun x y x0 y0 ne lt e1 e2 => ?_
  rcases Nat.lt_or_gt_of_ne (ne rfl) with hxy | hxy
  · exact hc ⟨x, y, x0, hxy, by omega, e1, e2⟩
  · refine hc ⟨y, x, y0, hxy, by omega, e1.symm, ?_⟩
    rw [Nat.add_comm, e2, e1]

theorem upperBound {n : ℕ} (h : Refuted true (n + 2) []) : Schur.UpperBound 4 n := by
  intro c
  by_contra hc
  exact h.good_false (col := c) fun x y x0 y0 _ lt e1 e2 =>
    hc ⟨x, y, x0, y0, by omega, e1, e2⟩

lemma forall_nil (w : Bool) (T : ℕ) : ∀ q ∈ ([] : List (List (Fin 4))), Refuted w T q :=
  fun _ h => nomatch h

lemma forall_cons (w : Bool) (T : ℕ) (q : List (Fin 4)) (l : List (List (Fin 4)))
    (h : Refuted w T q) (hl : ∀ p ∈ l, Refuted w T p) : ∀ p ∈ q :: l, Refuted w T p :=
  List.forall_mem_cons.2 ⟨h, hl⟩

end

end LeapsInBounds.Proofs.SchurFour
