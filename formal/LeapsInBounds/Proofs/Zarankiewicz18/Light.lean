import LeapsInBounds.Proofs.Zarankiewicz18.Pack
import LeapsInBounds.Proofs.Zarankiewicz18.QuadSound

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-!
Search over the rows of size at most 6, after the larger rows are fixed.
`a` lists the chosen rows, latest first. `onOf a` and `twOf a` collect the four-sets of
columns covered at least once and twice. No four-set may be covered three times.
Rows are taken from one size at a time, in decreasing order of their place in the pool.
-/
namespace Karp
open Z18Eq196.Rect (bits)

/-- Signature of a mask: `N` lists, for each column, the four-sets avoiding it. -/
noncomputable def sigA : List Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun m _ ih x acc => force (isZero (Nat.mod x 2) (Nat.land acc m) acc) (ih (Nat.div x 2)))

theorem sigA_bit (N : List Nat) : ∀ x acc i, (sigA N x acc).testBit i = true →
    acc.testBit i = true ∧ ∀ j (h : j < N.length), x.testBit j = false → N[j].testBit i = true := by
  induction N with
  | nil => intro x acc i h; exact ⟨h, by intro j h; simp at h⟩
  | cons m N ih =>
    intro x acc i h
    change (force (isZero (x % 2) (acc &&& m) acc) (sigA N (x/2))).testBit i = true at h
    rw [force_eq, isZero_eq] at h
    obtain ⟨a, b⟩ := ih _ _ _ h
    have sh : ∀ j, x.testBit (j+1) = (x/2).testBit j := fun j => Nat.testBit_succ x j
    by_cases e : x % 2 = 0
    · rw [ite_eq_left e, Nat.testBit_and, Bool.and_eq_true] at a
      refine ⟨a.1, ?_⟩
      intro j hj hx
      cases j with
      | zero => exact a.2
      | succ j => exact b j (by simpa using hj) (by rw [← sh]; exact hx)
    · rw [ite_eq_right e] at a
      refine ⟨a, ?_⟩
      intro j hj hx
      cases j with
      | zero => rw [Nat.testBit_zero] at hx; simp at hx; omega
      | succ j => exact b j (by simpa using hj) (by rw [← sh]; exact hx)

theorem sigA_lt {q : Nat} (N : List Nat) : ∀ x acc, acc < 2^q → sigA N x acc < 2^q := by
  induction N with
  | nil => intro x acc h; exact h
  | cons m N ih =>
    intro x acc h
    change force (isZero (x % 2) (acc &&& m) acc) (sigA N (x/2)) < 2^q
    rw [force_eq, isZero_eq]
    apply ih; split
    · exact Nat.lt_of_le_of_lt Nat.and_le_left h
    · exact h

/-! ### covered once and twice -/
section
variable (sg : Nat → Nat)

noncomputable def onOf : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ r => Nat.lor r (sg x))
noncomputable def twOf : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x a r => Nat.lor r (Nat.land (onOf sg a) (sg x)))

def Tri (l : List Nat) : Prop := ∀ x y z, [x,y,z].Sublist l → sg x &&& sg y &&& sg z = 0

theorem onOf_bit (a : List Nat) (b : Nat) (h : (onOf sg a).testBit b = true) :
    ∃ z ∈ a, (sg z).testBit b = true := by
  induction a with
  | nil => simp [onOf] at h
  | cons x a ih =>
    change (onOf sg a ||| sg x).testBit b = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨z, hz, e⟩ := ih h; exact ⟨z, by simp [hz], e⟩
    · exact ⟨x, by simp, h⟩

theorem twOf_bit (a : List Nat) (b : Nat) (h : (twOf sg a).testBit b = true) :
    ∃ x z, [x,z].Sublist a ∧ (sg x).testBit b = true ∧ (sg z).testBit b = true := by
  induction a with
  | nil => simp [twOf] at h
  | cons x a ih =>
    change (twOf sg a ||| (onOf sg a &&& sg x)).testBit b = true at h
    rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, g⟩
    · obtain ⟨y, z, s, e⟩ := ih h; exact ⟨y, z, s.cons _, e⟩
    · obtain ⟨z, hz, e⟩ := onOf_bit sg a b h
      exact ⟨x, z, (List.singleton_sublist.mpr hz).cons_cons x, g, e⟩

theorem disjoint_two {a t : List Nat} (h : Tri sg (a ++ t)) {y : Nat} (hy : y ∈ t) :
    sg y &&& twOf sg a = 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.zero_testBit, Nat.testBit_and]
  cases e : (twOf sg a).testBit b with
  | false => simp
  | true =>
    obtain ⟨x, z, s, f, g⟩ := twOf_bit sg a b e
    have := h x z y (by simpa using s.append (List.singleton_sublist.mpr hy))
    have c := congrArg (fun n => n.testBit b) this
    simpa [Nat.testBit_and, f, g] using c

theorem onOf_lt {q : Nat} (a : List Nat) (h : ∀ x ∈ a, sg x < 2^q) : onOf sg a < 2^q := by
  induction a with
  | nil => exact Nat.pow_pos (by omega)
  | cons x a ih => exact Nat.or_lt_two_pow (ih fun y hy => h y (by simp [hy])) (h x (by simp))

theorem twOf_lt {q : Nat} (a : List Nat) (h : ∀ x ∈ a, sg x < 2^q) : twOf sg a < 2^q := by
  induction a with
  | nil => exact Nat.pow_pos (by omega)
  | cons x a ih =>
    exact Nat.or_lt_two_pow (ih fun y hy => h y (by simp [hy]))
      (Nat.lt_of_le_of_lt Nat.and_le_right (h x (by simp)))
end

/-! ### one size of rows -/

/-- Compatible candidates below bit `m`, with a salt in field 0. -/
noncomputable def next (P R H T m : Nat) : Nat :=
  Nat.add (Nat.mod (sel P R H T) (Nat.pow 2 m)) (Nat.mod T 2305843009213693951)

theorem next_bit {B P R H T m b : Nat} (hB : 61 ≤ B) (hb : B ≤ b) (hm : b < m)
    (h : (sel (2^B*P) (2^B*R) (2^B*H) T).testBit b = true) :
    (next (2^B*P) (2^B*R) (2^B*H) T m).testBit b = true := by
  show (sel (2^B*P) (2^B*R) (2^B*H) T % 2^m + T % 2305843009213693951).testBit b = true
  rw [sel_shift] at h ⊢
  have e : 2^m = 2^B * 2^(m-B) := by rw [← Nat.pow_add]; congr 1; omega
  have s : T % 2305843009213693951 < 2^B :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_trans (by decide : _ ≤ 2^61) (Nat.pow_le_pow_right (by omega) hB))
  rw [e, Nat.mul_mod_mul_left, Nat.add_comm, split_bit s, ite_eq_right (by omega), Nat.testBit_mod_two_pow]
  have z := @split_bit B 0 (sel P R H T) b (Nat.pow_pos (by omega))
  rw [Nat.zero_add, ite_eq_right (by omega)] at z
  rw [z] at h; simp [h]; omega

noncomputable def stage (k B G : Nat) (fd : Nat → Nat) (P R H n X d : Nat) (leaf : Nat → List Nat → Bool)
    (skip : Nat → Nat → Nat → List Nat → Bool) : Nat → Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ a => leaf d a)
    (fun L ih S on tw a => force S fun S => force on fun on =>
      cond (loop B fd (fun b i => force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) G) fun g =>
          force (Nat.lor tw (Nat.land on g)) fun tw =>
          ih (next P R H tw (Nat.succ b)) (Nat.lor on g) tw
            (List.cons (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) a)) n S)
        (cond (Nat.ble (Nat.succ L) d) (skip (Nat.succ L) on tw a) true) false)

theorem next_lt {B P R H T r : Nat} (hB : 61 ≤ B) :
    next (2^B*P) (2^B*R) (2^B*H) T (B + r) < 2^(B + r) := by
  show sel (2^B*P) (2^B*R) (2^B*H) T % 2^(B+r) + T % 2305843009213693951 < 2^(B+r)
  have sl : 2305843009213693951 ≤ 2^B := Nat.le_trans (by decide : _ ≤ 2^61) (Nat.pow_le_pow_right (by omega) hB)
  have t : T % 2305843009213693951 < 2^B := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) sl
  rw [sel_shift, Nat.pow_add, Nat.mul_mod_mul_left]
  have m := Nat.mod_lt (sel P R H T) (Nat.pow_pos (n := r) (by omega : 0 < 2))
  have n := Nat.mul_le_mul_left (2^B) m
  rw [Nat.succ_eq_add_one, Nat.mul_succ] at n; omega

theorem stage_succ (k B G : Nat) (fd : Nat → Nat) (P R H n X d : Nat) (leaf : Nat → List Nat → Bool)
    (skip : Nat → Nat → Nat → List Nat → Bool) (L S on tw : Nat) (a : List Nat) :
    stage k B G fd P R H n X d leaf skip (L+1) S on tw a =
      cond (loop B fd (fun b i =>
          stage k B G fd P R H n X d leaf skip L
            (next P R H (Nat.lor tw (Nat.land on (Nat.mod (Nat.shiftRight P (Nat.mul B i)) G))) (Nat.succ b))
            (Nat.lor on (Nat.mod (Nat.shiftRight P (Nat.mul B i)) G))
            (Nat.lor tw (Nat.land on (Nat.mod (Nat.shiftRight P (Nat.mul B i)) G)))
            (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k) :: a)) n S)
        (cond (Nat.ble (Nat.succ L) d) (skip (Nat.succ L) on tw a) true) false := by
  have e : stage k B G fd P R H n X d leaf skip (L+1) S on tw a = force S (fun S => force on fun on =>
      cond (loop B fd (fun b i => force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) G) fun g =>
          force (Nat.lor tw (Nat.land on g)) fun tw =>
          stage k B G fd P R H n X d leaf skip L (next P R H tw (Nat.succ b)) (Nat.lor on g) tw
            (List.cons (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) a)) n S)
        (cond (Nat.ble (Nat.succ L) d) (skip (Nat.succ L) on tw a) true) false) := rfl
  rw [e]; simp only [force_eq]

theorem cond_and {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all

def wt (k : Nat) (l : List Nat) : Nat := (l.map (bits k)).sum

/-- Take the located element with the largest place. -/
theorem pick {α : Type} (loc : α → Nat → Prop) (late : α → Prop) (t : List α)
    (h : ∀ x ∈ t, (∃ i, loc x i) ∨ late x) (ex : ∃ x ∈ t, ∃ i, loc x i) :
    ∃ u x v i, t = u ++ x :: v ∧ loc x i ∧ ∀ y ∈ u ++ v, (∃ j, j ≤ i ∧ loc y j) ∨ late y := by
  induction t with
  | nil => simp at ex
  | cons x t ih =>
    by_cases ex' : ∃ x ∈ t, ∃ i, loc x i
    · obtain ⟨u, y, v, i, rfl, hy, rest⟩ := ih (fun z hz => h z (by simp [hz])) ex'
      rcases h x (by simp) with ⟨j, hj⟩ | hl
      · by_cases le : j ≤ i
        · refine ⟨x::u, y, v, i, rfl, hy, ?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl ⟨j, le, hj⟩
          · exact rest z hz
        · refine ⟨[], x, u ++ y :: v, j, rfl, hj, ?_⟩
          intro z hz
          rcases List.mem_append.mp (by simpa using hz : z ∈ u ++ y :: v) with hz | hz
          · rcases rest z (by simp [hz]) with ⟨m, hm, l⟩ | l
            · exact Or.inl ⟨m, by omega, l⟩
            · exact Or.inr l
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl ⟨i, by omega, hy⟩
            · rcases rest z (by simp [hz]) with ⟨m, hm, l⟩ | l
              · exact Or.inl ⟨m, by omega, l⟩
              · exact Or.inr l
      · refine ⟨x::u, y, v, i, rfl, hy, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr hl
        · exact rest z hz
    · obtain ⟨y, hy, i, hi⟩ := ex
      rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨[], y, t, i, rfl, hi, ?_⟩
        intro z hz
        rcases h z (by simp at hz; simp [hz]) with l | l
        · exact (ex' ⟨z, by simpa using hz, l⟩).elim
        · exact Or.inr l
      · exact (ex' ⟨y, hy, i, hi⟩).elim

/-- What a packed pool has to satisfy for the list `ps` of masks. -/
structure Holds (sg : Nat → Nat) (q k : Nat) (ps : List Nat) (P R H X : Nat) : Prop where
  p : P = 2^(q+1) * pack (q+1) (ps.map sg)
  r : R = 2^(q+1) * ones (q+1) ps.length
  h : H = 2^(q+1) * (ones (q+1) ps.length * 2^q)
  x : X = 2^k * pack k ps
  sig : ∀ x ∈ ps, sg x < 2^q
  fit : ∀ x ∈ ps, x < 2^k

section
variable {sg : Nat → Nat} {q k : Nat} {ps : List Nat} {P R H X : Nat}

theorem Holds.sel (hp : Holds sg q k ps P R H X) (hq : 60 ≤ q) {T m j : Nat} (hT : T < 2^q)
    (hj : j < ps.length) (z : sg ps[j] &&& T = 0) (hm : (q+1)*(j+1)+q < m) :
    (next P R H T m).testBit ((q+1)*(j+1)+q) = true := by
  rw [hp.p, hp.r, hp.h]
  apply next_bit (by omega) (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)) hm
  have s := sel_bit hT (ps.map sg) (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hp.sig y hy)
    j (by simpa using hj) (by simpa using z)
  rw [sel_shift]
  have e := @split_bit (q+1) 0 (Karp.sel (pack (q+1) (ps.map sg)) (ones (q+1) ps.length) (ones (q+1) ps.length * 2^q) T)
    ((q+1)*(j+1)+q) (Nat.pow_pos (by omega))
  rw [Nat.zero_add, ite_eq_right (by rw [Nat.mul_succ]; omega)] at e
  rw [e, show (q+1)*(j+1)+q - (q+1) = (q+1)*j+q by rw [Nat.mul_succ]; omega]
  simpa using s

theorem Holds.field (hp : Holds sg q k ps P R H X) {i : Nat} (hi : i < ps.length) :
    Nat.mod (Nat.shiftRight P (Nat.mul (q+1) (i+1))) (2^(q+1)) = sg ps[i] := by
  have := fld_shift (q+1) (pack (q+1) (ps.map sg)) i
  rw [fld_pack (by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_of_lt_of_le (hp.sig y hy) (Nat.pow_le_pow_right (by omega) (by omega))) i (by simpa using hi)] at this
  rw [hp.p]; simpa [fld] using this

theorem Holds.cell (hp : Holds sg q k ps P R H X) {i : Nat} (hi : i < ps.length) :
    Nat.mod (Nat.shiftRight X (Nat.mul k (i+1))) (Nat.pow 2 k) = ps[i] := by
  have := fld_shift k (pack k ps) i
  rw [fld_pack hp.fit i hi] at this
  rw [hp.x]; exact this

theorem Holds.cell' (hp : Holds sg q k ps P R H X) {i : Nat} (hi : i < ps.length) :
    Nat.mod (Nat.shiftRight X (Nat.mul k (i+1))) (2^k) = ps[i] := hp.cell hi

theorem div_field (q i : Nat) : ((q+1)*(i+1)+q)/(q+1) = i+1 := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]

def Loc (q : Nat) (ps : List Nat) (S x i : Nat) : Prop :=
  ∃ h : i < ps.length, ps[i] = x ∧ S.testBit ((q+1)*(i+1)+q) = true

theorem stage_sound (hp : Holds sg q k ps P R H X) (hq : 60 ≤ q)
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l)
    {late : Nat → Prop} {fd : Nat → Nat} {need d e n : Nat} {leaf : Nat → List Nat → Bool}
    {skip : Nat → Nat → Nat → List Nat → Bool}
    (small : ∀ {l}, Q l → ∀ x ∈ l, sg x < 2^q)
    (size : ∀ x ∈ ps, bits k x + e = 6) (lsize : ∀ x, late x → bits k x + e + 1 ≤ 6)
    (hleaf : ∀ a, wt k a = need + d → leaf d a = true → Q a → False)
    (hskip : ∀ L a, L ≤ d → wt k a + 6*L = need + d + e*L → skip L (onOf sg a) (twOf sg a) a = true →
      ∀ t, t.length = L → Q (a ++ t) → (∀ x ∈ t, late x) → need ≤ wt k a + wt k t → False) :
    ∀ L S a, wt k a + 6*L = need + d + e*L →
      stage k (q+1) (2^(q+1)) fd P R H n X d leaf skip L S (onOf sg a) (twOf sg a) a = true →
      ∀ t, t.length = L → Q (a ++ t) → (∀ x ∈ t, (∃ i, Loc q ps S x i) ∨ late x) →
      need ≤ wt k a + wt k t → False := by
  intro L
  induction L with
  | zero =>
    intro S a w h t len hQ _ _
    have : t = [] := List.eq_nil_of_length_eq_zero len
    subst t
    exact hleaf a (by simpa using w) h (by simpa using hQ)
  | succ L ih =>
    intro S a w h t len hQ loc hw
    rw [stage_succ] at h
    obtain ⟨hl, h⟩ := cond_and h
    by_cases ex : ∃ x ∈ t, ∃ i, Loc q ps S x i
    · obtain ⟨u, x, v, i, rfl, ⟨hi, hx, hb⟩, rest⟩ := pick (Loc q ps S) late t loc ex
      have g := loop_sound hl _ hb (by rw [div_field]; omega)
      rw [div_field] at g
      simp only [hp.field hi, hp.cell hi, hx] at g
      have pr : (a ++ (u ++ x :: v)).Perm ((x::a) ++ (u ++ v)) := by
        refine List.Perm.trans (List.Perm.append_left a List.perm_middle) ?_
        exact List.perm_middle
      have hQ' := perm pr hQ
      have sz := size x (hx ▸ List.getElem_mem hi)
      have wx : wt k (x::a) = bits k x + wt k a := by simp [wt]
      have wt' : wt k (u ++ x :: v) = bits k x + wt k (u ++ v) := by simp [wt]; omega
      refine ih _ (x::a) ?_ g (u++v) (by simp at len ⊢; omega) hQ' ?_ (by omega)
      · rw [wx]; rw [Nat.mul_succ, Nat.mul_succ] at w; omega
      · intro y hy
        rcases rest y hy with ⟨j, le, hj, ey, _⟩ | l
        · refine Or.inl ⟨j, hj, ey, ?_⟩
          have lt : twOf sg (x::a) < 2^q := twOf_lt sg _ (fun z hz => small hQ' z (List.mem_append_left _ hz))
          exact hp.sel hq lt hj (by rw [ey]; exact disjoint_two sg (tri hQ') hy)
            (by have := Nat.mul_le_mul_left (q+1) (Nat.succ_le_succ le)
                simp only [Nat.succ_eq_add_one] at this; omega)
        · exact Or.inr l
    · have all : ∀ x ∈ t, late x := fun x hx => (loc x hx).resolve_left (fun l => ex ⟨x, hx, l⟩)
      have bound : ∀ t : List Nat, (∀ x ∈ t, late x) → wt k t + (e+1)*t.length ≤ 6*t.length := by
        intro t ht
        induction t with
        | nil => simp [wt]
        | cons x t ih =>
          have a := ih (fun y hy => ht y (by simp [hy]))
          have b := lsize x (ht x (by simp))
          simp only [wt, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at a ⊢; omega
      have b := bound t all
      rw [len, Nat.add_mul, Nat.one_mul] at b
      have le : L+1 ≤ d := by omega
      have lb : Nat.ble (Nat.succ L) d = true := Nat.ble_eq_true_of_le le
      rw [lb] at h
      exact hskip (L+1) a le w h t len hQ all hw
end

/-! ### all sizes, and the entry from a fixed prefix -/

structure Pool where
  n : Nat
  P : Nat
  R : Nat
  H : Nat
  X : Nat

noncomputable def stages (k B G : Nat) (fd : Nat → Nat) (leaf : Nat → List Nat → Bool) :
    List Pool → Nat → Nat → Nat → Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ _ _ => false)
    (fun p _ ih d L on tw a => force (Nat.sub d L) fun d =>
      stage k B G fd p.P p.R p.H (Nat.add p.n 2) p.X d leaf (ih d) L (next p.P p.R p.H tw (Nat.mul B (Nat.succ p.n))) on tw a)

theorem stages_cons (k B G : Nat) (fd : Nat → Nat) (leaf : Nat → List Nat → Bool) (p : Pool) (ps : List Pool) (d L on tw : Nat) (a : List Nat) :
    stages k B G fd leaf (p::ps) d L on tw a =
      stage k B G fd p.P p.R p.H (Nat.add p.n 2) p.X (d-L) leaf (stages k B G fd leaf ps (d-L)) L
        (next p.P p.R p.H tw (Nat.mul B (Nat.succ p.n))) on tw a := by
  have e : stages k B G fd leaf (p::ps) d L on tw a = force (Nat.sub d L) (fun d =>
      stage k B G fd p.P p.R p.H (Nat.add p.n 2) p.X d leaf (stages k B G fd leaf ps d) L
        (next p.P p.R p.H tw (Nat.mul B (Nat.succ p.n))) on tw a) := rfl
  rw [e, force_eq]; rfl

/-- Each pool lists all masks of its size `6-e`. -/
def Chain (sg : Nat → Nat) (q k : Nat) : List Pool → Nat → Prop
  | [], e => 7 ≤ e
  | p::r, e => (∃ ps : List Nat, Holds sg q k ps p.P p.R p.H p.X ∧ p.n = ps.length ∧
      (∀ x ∈ ps, bits k x + e = 6) ∧ ∀ x, x < 2^k → bits k x + e = 6 → x ∈ ps) ∧ Chain sg q k r (e+1)

section
variable {sg : Nat → Nat} {q k : Nat}

theorem Holds.start {ps : List Nat} {P R H X : Nat} (hp : Holds sg q k ps P R H X) (hq : 60 ≤ q)
    {T : Nat} (hT : T < 2^q) {x : Nat} (hx : x ∈ ps) (z : sg x &&& T = 0) :
    ∃ i, Loc q ps (next P R H T (Nat.mul (q+1) (Nat.succ ps.length))) x i := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, e, hp.sel hq hT hi (by rw [e]; exact z) ?_⟩
  have := Nat.mul_le_mul_left (q+1) (Nat.succ_le_succ hi)
  show _ < (q+1) * (ps.length+1)
  simp only [Nat.succ_eq_add_one, Nat.mul_add] at this ⊢; omega

theorem stages_sound (hq : 60 ≤ q)
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l)
    (small : ∀ {l}, Q l → ∀ x ∈ l, sg x < 2^q)
    {fd : Nat → Nat} {need : Nat} {leaf : Nat → List Nat → Bool}
    (hleaf : ∀ d a, wt k a = need + d → leaf d a = true → Q a → False) :
    ∀ ps e d L a, Chain sg q k ps (e+1) → L ≤ d → wt k a + 6*L = need + d + e*L →
      stages k (q+1) (2^(q+1)) fd leaf ps d L (onOf sg a) (twOf sg a) a = true →
      ∀ t, t.length = L → Q (a ++ t) → (∀ x ∈ t, x < 2^k ∧ bits k x + e + 1 ≤ 6) →
      need ≤ wt k a + wt k t → False := by
  intro ps
  induction ps with
  | nil => intro e d L a _ _ _ h; simp [stages] at h
  | cons p ps ih =>
    intro e d L a ch le w h t len hQ late hw
    obtain ⟨⟨l, hp, hn, hs, hc⟩, ch⟩ := ch
    rw [stages_cons] at h
    refine stage_sound hp hq perm tri (late := fun x => x < 2^k ∧ bits k x + (e+1) + 1 ≤ 6) small hs
      (fun x hx => hx.2) (hleaf (d-L)) ?_ L _ a ?_ h t len hQ ?_ hw
    · intro L' a' le' w' h' t' len' hQ' late' hw'
      exact ih (e+1) (d-L) L' a' ch le' w' h' t' len' hQ' late' hw'
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · intro x hx
      have b := late x hx
      by_cases eq : bits k x + (e+1) = 6
      · left; rw [hn]
        exact hp.start hq (twOf_lt sg _ fun z hz => small hQ z (List.mem_append_left _ hz)) (hc x b.1 eq)
          (disjoint_two sg (tri hQ) hx)
      · right; exact ⟨b.1, by omega⟩

/-- Copy the candidates in `S` into a shorter pool. -/
noncomputable def repack (B G : Nat) (fd : Nat → Nat) (k K N P X : Nat) (cont : Nat → Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ => false)
    (fun _ ih S m P' R' X' => cond (Nat.blt S (Nat.pow 2 B)) (cont m P' R' X')
      (force (fd (Nat.xor S (Nat.sub S (Nat.pow 2 B)))) fun b => force (Nat.div b B) fun i =>
       isZero i false (cond (Nat.ble i N)
        (force (Nat.add (Nat.mod (Nat.shiftRight P (Nat.mul B i)) G) (Nat.mul G P')) fun P' =>
         force (Nat.add 1 (Nat.mul G R')) fun R' =>
         force (Nat.add (Nat.mod (Nat.shiftRight X (Nat.mul k i)) K) (Nat.mul K X')) fun X' =>
         force (Nat.xor S (Nat.pow 2 b)) fun S => ih S (Nat.succ m) P' R' X') false)))

theorem repack_sound {ps : List Nat} {P R H X : Nat} (hp : Holds sg q k ps P R H X) {fd : Nat → Nat}
    {cont : Nat → Nat → Nat → Nat → Bool} :
    ∀ f S acc, (∀ x ∈ acc, x ∈ ps) →
      repack (q+1) (2^(q+1)) fd k (2^k) ps.length P X cont f S acc.length (pack (q+1) (acc.map sg))
        (ones (q+1) acc.length) (pack k acc) = true →
      ∃ l : List Nat, (∀ x ∈ acc, x ∈ l) ∧ (∀ x ∈ l, x ∈ ps) ∧
        (∀ x i, Loc q ps S x i → x ∈ l) ∧
        cont l.length (pack (q+1) (l.map sg)) (ones (q+1) l.length) (pack k l) = true := by
  intro f
  induction f with
  | zero => intro S acc _ h; simp [repack] at h
  | succ f ih =>
    intro S acc sub h
    have e : ∀ m P' R' X', repack (q+1) (2^(q+1)) fd k (2^k) ps.length P X cont (f+1) S m P' R' X' =
      cond (Nat.blt S (Nat.pow 2 (q+1))) (cont m P' R' X')
      (force (fd (Nat.xor S (Nat.sub S (Nat.pow 2 (q+1))))) fun b => force (Nat.div b (q+1)) fun i =>
       isZero i false (cond (Nat.ble i ps.length)
        (force (Nat.add (Nat.mod (Nat.shiftRight P (Nat.mul (q+1) i)) (2^(q+1))) (Nat.mul (2^(q+1)) P')) fun P' =>
         force (Nat.add 1 (Nat.mul (2^(q+1)) R')) fun R' =>
         force (Nat.add (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (2^k)) (Nat.mul (2^k) X')) fun X' =>
         force (Nat.xor S (Nat.pow 2 b)) fun S =>
          repack (q+1) (2^(q+1)) fd k (2^k) ps.length P X cont f S (Nat.succ m) P' R' X') false)) := fun _ _ _ _ => rfl
    rw [e] at h
    cases z : Nat.blt S (Nat.pow 2 (q+1)) with
    | true =>
      rw [z, Bool.cond_true] at h
      refine ⟨acc, fun _ h => h, sub, ?_, h⟩
      rintro x i ⟨hi, _, hb⟩
      have := small_bit z hb
      rw [div_field] at this; omega
    | false =>
      rw [z, Bool.cond_false] at h
      simp only [force_eq, isZero_eq] at h
      generalize fd (Nat.xor S (Nat.sub S (Nat.pow 2 (q+1)))) = b at h
      split at h
      · simp at h
      rename_i nz
      obtain ⟨h1, h⟩ := cond_and h
      obtain ⟨i, hi⟩ : ∃ i, Nat.div b (q+1) = i+1 := ⟨Nat.div b (q+1) - 1, by have := Nat.pos_of_ne_zero nz; omega⟩
      have lt : i < ps.length := by have := Nat.le_of_ble_eq_true h1; omega
      rw [hi, hp.field lt, hp.cell' lt] at h
      obtain ⟨l, h1, h2, h3, h4⟩ := ih (S ^^^ 2^b) (ps[i]::acc)
        (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · exact List.getElem_mem lt
            · exact sub x hx) h
      refine ⟨l, fun x hx => h1 x (by simp [hx]), h2, ?_, h4⟩
      rintro x j ⟨hj, ex, bj⟩
      by_cases e : (q+1)*(j+1)+q = b
      · have hi : b/(q+1) = i+1 := hi
        rw [← e, div_field] at hi
        have : j = i := by omega
        subst this; exact h1 x (by simp [ex])
      · exact h3 x j ⟨hj, ex, by rw [Nat.testBit_xor, bj, Nat.testBit_two_pow_of_ne (Ne.symm e)]; rfl⟩

def codeOf (k : Nat) : List Nat → Nat
  | [] => 1
  | x::a => codeOf k a * 2^k + x

/-- Read the rows of a prefix, latest first, and continue. -/
noncomputable def dec (k : Nat) : Nat → Nat → (List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ _ => false)
    (fun _ ih c f => force (Nat.div c (Nat.pow 2 k)) fun c' => isZero c' (f [])
      (force (Nat.mod c (Nat.pow 2 k)) fun x => ih c' fun a => f (x::a)))

theorem codeOf_pos (k : Nat) (a : List Nat) : 1 ≤ codeOf k a := by
  induction a with
  | nil => exact Nat.le_refl 1
  | cons x a ih =>
    have : 1 * 2^0 ≤ codeOf k a * 2^k := Nat.mul_le_mul ih (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [codeOf]; omega

theorem dec_sound {k : Nat} (hk : 1 ≤ k) : ∀ (n : Nat) (a : List Nat) (f : List Nat → Bool), (∀ x ∈ a, x < 2^k) →
    dec k n (codeOf k a) f = true → f a = true := by
  intro n
  induction n with
  | zero => intro a f _ h; simp [dec] at h
  | succ n ih =>
    intro a f ha h
    have e : ∀ c, dec k (n+1) c f = force (Nat.div c (Nat.pow 2 k)) (fun c' => isZero c' (f [])
      (force (Nat.mod c (Nat.pow 2 k)) fun x => dec k n c' fun a => f (x::a))) := fun _ => rfl
    rw [e] at h; simp only [force_eq, isZero_eq] at h
    have two : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by omega) hk
    cases a with
    | nil =>
      have : Nat.div (codeOf k []) (Nat.pow 2 k) = 0 := Nat.div_eq_of_lt (by show 1 < 2^k; omega)
      rw [this] at h; simpa using h
    | cons x a =>
      have hx := ha x (by simp)
      have d : Nat.div (codeOf k (x::a)) (Nat.pow 2 k) = codeOf k a := by
        show (codeOf k a * 2^k + x) / 2^k = _
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]; rfl
      have m : Nat.mod (codeOf k (x::a)) (Nat.pow 2 k) = x := by
        show (codeOf k a * 2^k + x) % 2^k = _
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
      rw [d, m, ite_eq_right (by have := codeOf_pos k a; omega)] at h
      exact ih a _ (fun y hy => ha y (by simp [hy])) h

/-- All completions of a prefix by rows of size at most 6. -/
noncomputable def light (sg : Nat → Nat) (k q B G : Nat) (fd : Nat → Nat) (need : Nat) (leaf : Nat → List Nat → Bool)
    (six : Pool) (rest : List Pool) (code : Nat) : Bool :=
  dec k 18 code fun a => force (wt k a) fun w => force (Nat.sub 17 a.length) fun L =>
    cond (Nat.ble need (Nat.add w (Nat.mul 6 L)))
      (force (onOf sg a) fun on => force (twOf sg a) fun tw =>
       force (Nat.sub (Nat.add w (Nat.mul 6 L)) need) fun d =>
       force (next six.P six.R six.H tw (Nat.mul B (Nat.succ six.n))) fun S =>
       repack B G fd k (2^k) six.n six.P six.X (fun m P R X => force (Nat.mul G P) fun P => force (Nat.mul G R) fun R =>
          force (Nat.mul R (2^q)) fun H => force (Nat.mul (2^k) X) fun X =>
          stage k B G fd P R H (Nat.add m 2) X d leaf (stages k B G fd leaf rest d) L
            (next P R H tw (Nat.mul B (Nat.succ m))) on tw a) (Nat.add six.n 2) S 0 0 0 0) true

theorem light_sound (hq : 60 ≤ q) (hk : 1 ≤ k)
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l)
    (small : ∀ {l}, Q l → ∀ x ∈ l, sg x < 2^q ∧ x < 2^k)
    {fd : Nat → Nat} {need : Nat} {leaf : Nat → List Nat → Bool}
    (hleaf : ∀ d a, wt k a = need + d → leaf d a = true → Q a → False)
    {six : Pool} {rest : List Pool} (ch : Chain sg q k (six::rest) 0) (a t : List Nat)
    (h : light sg k q (q+1) (2^(q+1)) fd need leaf six rest (codeOf k a) = true)
    (len : a.length + t.length = 17) (hQ : Q (a ++ t)) (le6 : ∀ x ∈ t, bits k x ≤ 6)
    (hw : need ≤ wt k a + wt k t) : False := by
  have h := dec_sound hk 18 a _ (fun x hx => (small hQ x (by simp [hx])).2) h
  simp only [force_eq] at h
  obtain ⟨⟨ps, hp, hn, hs, hc⟩, ch⟩ := ch
  have L : Nat.sub 17 a.length = t.length := by show 17 - a.length = _; omega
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
  try simp only [force_eq] at h4
  have hl : Holds sg q k l (Nat.mul (2^(q+1)) (pack (q+1) (l.map sg))) (Nat.mul (2^(q+1)) (ones (q+1) l.length))
      (Nat.mul (Nat.mul (2^(q+1)) (ones (q+1) l.length)) (2^q)) (Nat.mul (2^k) (pack k l)) :=
    ⟨rfl, rfl, Nat.mul_assoc _ _ _, rfl, fun x hx => hp.sig x (h2 x hx), fun x hx => hp.fit x (h2 x hx)⟩
  have le' : need + (wt k a + 6*t.length - need) = wt k a + 6*t.length := by omega
  refine stage_sound hl hq perm tri (e := 0) (need := need) (late := fun x => x < 2^k ∧ bits k x + 0 + 1 ≤ 6) sm
    (fun x hx => hs x (h2 x hx)) (fun x hx => hx.2) (hleaf _) ?_ _ _ a ?_ h4 t rfl hQ ?_ hw
  · intro L' a' le1 w' h' t' len' hQ' late' hw'
    exact stages_sound hq perm tri sm hleaf rest 0 _ L' a' ch le1 w' h' t' len' hQ' late' hw'
  · show _ = need + (wt k a + 6*t.length - need) + 0 * t.length; omega
  · intro x hx
    have b := le6 x hx
    have f := (small hQ x (List.mem_append_right _ hx)).2
    by_cases eq : bits k x = 6
    · left
      have z := disjoint_two sg (tri hQ) hx
      obtain ⟨i, hi⟩ := hp.start hq lt (hc x f eq) z
      exact hl.start hq lt (h3 x i hi) z
    · right; exact ⟨f, by omega⟩
end
end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
