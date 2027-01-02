import LeapsInBounds.Proofs.Zarankiewicz17.Pop
import LeapsInBounds.Proofs.Zarankiewicz17.Swap

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
Faster search over the rows of size 6. After the larger rows are fixed, few candidates
remain. A set of candidates is one small number `S`, with bit `i` for place `i` of the
pool. Compatibility of a place with the prefix and with each chosen place is a mask,
which the kernel computes once and then reuses.
-/
namespace Karp
open Z17Core.Rect (bits)

/-- Gather the guard bits at distance `q+1` into the low bits. -/
noncomputable def dens (q X : Nat) : Nat := Nat.mod (Nat.shiftRight X q) (Nat.sub (Nat.pow 2 q) 1)

theorem gather {q : Nat} : ∀ (m X : Nat), ∃ c, c < 2^m ∧ (∀ i < m, c.testBit i = X.testBit ((q+1)*i+q)) ∧
    ∃ y, X &&& (ones (q+1) m * 2^q) = 2^q * y ∧ y % (2^q - 1) = c % (2^q - 1) := by
  intro m
  induction m with
  | zero => intro X; exact ⟨0, by simp, by simp, 0, by simp [ones], rfl⟩
  | succ m ih =>
    intro X
    have pos : 0 < 2^(q+1) := Nat.pow_pos (by omega)
    obtain ⟨c, c1, c2, y, y1, y2⟩ := ih (X / 2^(q+1))
    have sp : X = X % 2^(q+1) + 2^(q+1) * (X / 2^(q+1)) := by have := Nat.mod_add_div X (2^(q+1)); omega
    have low := Nat.mod_lt X pos
    have bit : ∀ j, X.testBit j = if j < q+1 then (X % 2^(q+1)).testBit j else (X / 2^(q+1)).testBit (j - (q+1)) := by
      intro j; conv => lhs; rw [sp]
      exact split_bit low
    have p2 : 2^(q+1) = 2 * 2^q := by rw [Nat.pow_succ, Nat.mul_comm]
    let b := if X.testBit q = true then 1 else 0
    have b1 : b ≤ 1 := by simp only [b]; split <;> omega
    have hb : X % 2^(q+1) &&& 2^q = 2^q * b := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_mul]
      by_cases e : q = j
      · subst e
        have : (X % 2^(q+1)).testBit q = X.testBit q := by rw [bit q, ite_eq_left (by omega)]
        rw [this]; simp only [b]; cases X.testBit q <;> simp
      · by_cases l : j < q
        · simp [e]; omega
        · have : (X % 2^(q+1)).testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) (by omega)))
          have b0 : b.testBit (j-q) = false := Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt b1 (Nat.one_lt_two_pow (by omega)))
          rw [this, b0]; simp
    refine ⟨b + 2*c, by rw [Nat.pow_succ]; omega, ?_, b + 2^(q+1) * y, ?_, ?_⟩
    · intro i hi
      have s := @split_bit 1 b c i (by omega)
      rw [Nat.pow_one] at s
      rw [s]
      cases i with
      | zero => simp only [b, Nat.mul_zero, Nat.zero_add]; cases X.testBit q <;> simp
      | succ i =>
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, c2 i (by omega), bit, ite_eq_right (by rw [Nat.mul_succ]; omega)]
        congr 1; rw [Nat.mul_succ]; omega
    · have e : ones (q+1) (m+1) * 2^q = 2^q + 2^(q+1) * (ones (q+1) m * 2^q) := by
        rw [ones, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [e]; conv => lhs; lhs; rw [sp]
      rw [split_land low (by omega), y1, hb, Nat.mul_add]; congr 1
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2^(q+1))]
    · by_cases q0 : q = 0
      · subst q0; simp [Nat.mod_one] at y2 ⊢; omega
      have q2 : 2^1 ≤ 2^q := Nat.pow_le_pow_right (by omega) (by omega)
      have e : 2^(q+1) * y = (2^q - 1) * (2*y) + 2*y := by
        rw [p2]; have : (2^q - 1) * (2*y) + 1*(2*y) = 2^q * (2*y) := by rw [← Nat.add_mul]; congr 1; omega
        rw [Nat.one_mul] at this; rw [this, Nat.mul_comm 2 (2^q), Nat.mul_assoc]
      rw [e, show b + ((2^q-1)*(2*y) + 2*y) = (b + 2*y) + (2^q-1)*(2*y) by omega, Nat.add_mul_mod_self_left,
        Nat.add_mod, Nat.mul_mod, y2, ← Nat.mul_mod, ← Nat.add_mod]

/-- Places of the pool that avoid `T`. -/
noncomputable def av (q P R H T : Nat) : Nat := dens q (sel P R H T)

theorem av_bit {q : Nat} {l : List Nat} (hm : l.length < q) (fit : ∀ x ∈ l, x < 2^q) {T : Nat} (hT : T < 2^q)
    {i : Nat} (hi : i < l.length) (z : l[i] &&& T = 0) :
    (av q (pack (q+1) l) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) T).testBit i = true := by
  have s := sel_bit hT l fit i hi z
  obtain ⟨c, c1, c2, y, y1, y2⟩ := gather (q := q) l.length
    (Nat.sub (ones (q+1) l.length * 2^q) (Nat.land (pack (q+1) l) (Nat.mul T (ones (q+1) l.length))))
  have e : sel (pack (q+1) l) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) T = 2^q * y := y1
  have lt : c < 2^q - 1 := by
    have : 2^(l.length+1) ≤ 2^q := Nat.pow_le_pow_right (by omega) hm
    rw [Nat.pow_succ] at this
    have := Nat.pow_pos (n := l.length) (by omega : 0 < 2)
    omega
  have : av q (pack (q+1) l) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) T = c := by
    unfold av; rw [e]
    show ((2^q * y) >>> q) % (2^q - 1) = c
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega)), y2, Nat.mod_eq_of_lt lt]
  rw [this, c2 i hi]
  have g : ∀ A, (A &&& (ones (q+1) l.length * 2^q)).testBit ((q+1)*i+q) = true → A.testBit ((q+1)*i+q) = true := by
    intro A h; rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  exact g _ s

theorem av_lt {q : Nat} {l : List Nat} (hm : l.length < q) (T : Nat) :
    av q (pack (q+1) l) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) T < 2^l.length := by
  obtain ⟨c, c1, _, y, y1, y2⟩ := gather (q := q) l.length
    (Nat.sub (ones (q+1) l.length * 2^q) (Nat.land (pack (q+1) l) (Nat.mul T (ones (q+1) l.length))))
  have e : sel (pack (q+1) l) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) T = 2^q * y := y1
  unfold av; rw [e]
  show ((2^q * y) >>> q) % (2^q - 1) < _
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega)), y2]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) c1

/-! ### the search

Every step names its continuation as a constant applied to arguments. The kernel then
copies little. `fb` evaluates a number and passes on the plain literal. -/

noncomputable def fb (x : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun p _ => f p) (Nat.succ x)
theorem fb_eq (x : Nat) (f : Nat → Bool) : fb x f = f x := rfl
noncomputable def zn (x a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) x
theorem zn_eq (x a b : Nat) : zn x a b = if x = 0 then a else b := by cases x <;> rfl

/-- Place of a bit of a number below `2^66`, from `2^(i+1)-1` modulo 67. Any answer is sound. -/
noncomputable def ix (v : Nat) : Nat := Nat.mod (Nat.shiftRight 3001147009393392114434821725556910417628411359150825059627807651809588077236611458307739617668559198655341048595696478626900946050920054849 (Nat.mul 7 v)) 128

/-- Places `i` of `S` for which field `i` of `D` has at least `t` elements in `S`. -/
noncomputable def enough (m S D t : Nat) : Nat :=
  Nat.land S (dens 63 (Nat.land (Nat.add (pop64 m (Nat.land (Nat.shiftRight D 64) (Nat.mul S (ones 64 m))))
    (Nat.mul (Nat.sub 9223372036854775808 t) (ones 64 m))) (Nat.mul (ones 64 m) 9223372036854775808)))

theorem enough_bit {m S D t i : Nat} (hm : m < 63) (hS : S < 2^m) (hi : i < m) (si : S.testBit i = true)
    (bs : List Nat) (nd : bs.Nodup) (hb : ∀ b ∈ bs, b < m ∧ S.testBit b = true ∧ D.testBit (64+64*i+b) = true) (le : t ≤ bs.length) :
    (enough m S D t).testBit i = true := by
  have s64 : S < 2^64 := Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega))
  let X := Nat.land (Nat.shiftRight D 64) (Nat.mul S (ones 64 m))
  have Xb : ∀ b, X.testBit b = (D.testBit (64+b) && (decide (b/64 < m) && S.testBit (b%64))) := by
    intro b; show ((D >>> 64) &&& (S * ones 64 m)).testBit b = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight]; congr 1
    have := rep_bit s64 (by omega) m b; exact this
  have Xl : X < 2^(64*m) := by
    apply Nat.lt_pow_two_of_testBit; intro b hb
    rw [Xb]; have : ¬ b/64 < m := by omega
    simp [this]
  obtain ⟨cs, c1, c2, c3⟩ := pop64_eq Xl
  have c := (c3 i hi).1
  have ge := seg_ge (n := 64*m) (X := X) (i := i) (by have := Nat.mul_le_mul_left 64 (show i+1 ≤ m from hi); omega) bs nd (by
    intro b h; obtain ⟨b1, b2, b3⟩ := hb b h
    refine ⟨by omega, ?_⟩
    rw [Xb, show (64*i+b)/64 = i by omega, show (64*i+b)%64 = b by omega, b2, ← Nat.add_assoc, b3]; simp [hi])
  rw [← c] at ge
  have ht : t ≤ 9223372036854775808 := by have := (c3 i hi).2; omega
  -- add the distance to the threshold: the top bit of a field tells whether its count is large enough
  have add : ∀ (l : List Nat) (v : Nat), pack 64 l + v * ones 64 l.length = pack 64 (l.map (· + v)) := by
    intro l v
    induction l with
    | nil => simp [pack, ones]
    | cons x l ih => simp only [pack, List.length_cons, ones, List.map_cons, ← ih, Nat.mul_add, Nat.mul_one]; rw [Nat.mul_left_comm v]; omega
  obtain ⟨e, e1, e2, y, y1, y2⟩ := gather (q := 63) m (pack 64 (cs.map (· + (9223372036854775808 - t))))
  have E : enough m S D t = S &&& (((pack 64 (cs.map (· + (9223372036854775808 - t))) &&& (ones 64 m * 2^63)) >>> 63) % (2^63 - 1)) := by
    have a := add cs (9223372036854775808 - t)
    rw [c1, ← c2] at a; rw [← a]; rfl
  have lt : e < 2^63 - 1 := by
    have : 2^(m+1) ≤ 2^63 := Nat.pow_le_pow_right (by omega) hm
    rw [Nat.pow_succ] at this
    have := Nat.pow_pos (n := m) (by omega : 0 < 2); omega
  rw [E, y1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega)), y2, Nat.mod_eq_of_lt lt, Nat.testBit_and, si, e2 i hi]
  have mem : cs.getD i 0 ∈ cs := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have all : ∀ x ∈ cs.map (· + (9223372036854775808 - t)), x < 2^64 := by
    intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have := (c3 j (by omega)).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
    have : cs[j] ≤ 64 := this
    show cs[j] + _ < 2^64
    omega
  have f := fld_pack all i (by simpa [c1] using hi)
  have b := fld_bit 64 (pack 64 (cs.map (· + (9223372036854775808 - t)))) i 63
  rw [f] at b
  have v : ((cs.map (· + (9223372036854775808 - t)))[i]'(by simpa [c1] using hi)) = cs.getD i 0 + (9223372036854775808 - t) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < cs.length by omega)]
  rw [v] at b
  have top : (cs.getD i 0 + (9223372036854775808 - t)).testBit 63 = true := by
    have h1 := (c3 i hi).2
    rw [show cs.getD i 0 + (9223372036854775808 - t) = 2^63 + (cs.getD i 0 - t) by omega, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (by omega)]; rfl
  rw [top] at b
  rw [show (63+1)*i+63 = 64*i+63 by omega]; simpa using b.symm

section
variable (row : Nat → Nat) (next : Nat → Nat → List Nat → Bool) (S D : Nat) (js : List Nat)

/-- Table of the child. The low 64 bits are a hash of the rest, for the kernel's cache. -/
noncomputable def kd (i : Nat) : Nat := Nat.add (Nat.land D (row i)) (Nat.mod (Nat.land D (row i)) 2305843009213693951)
noncomputable def st3 (ih : Nat → Bool) (C i : Nat) (S' : Nat) : Bool :=
  cond (next S' (kd row D i) (List.cons i js)) (fb (Nat.xor C (Nat.pow 2 i)) ih) false
noncomputable def st2 (ih : Nat → Bool) (C v : Nat) : Bool :=
  fb (Nat.land S (Nat.shiftRight D (Nat.add 64 (Nat.mul 64 (ix v))))) (st3 row next D js ih C (ix v))
noncomputable def st1 (ih : Nat → Bool) (C p : Nat) : Bool := fb (Nat.mod (Nat.xor C p) 67) (st2 row next S D js ih C)
/-- Try every place in `C`. -/
noncomputable def lp : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih C => Nat.rec (motive := fun _ => Bool) true (fun p _ => st1 row next S D js ih C p) C)

theorem lp_sound : ∀ f C, lp row next S D js f C = true → ∀ i, C.testBit i = true →
    next (S &&& (D >>> (64+64*i))) (kd row D i) (i::js) = true := by
  intro f
  induction f with
  | zero => intro C h; simp [lp] at h
  | succ f ih =>
    intro C h i hi
    cases C with
    | zero => simp at hi
    | succ p =>
      have h : cond (next (Nat.land S (Nat.shiftRight D (Nat.add 64 (Nat.mul 64 (ix (Nat.mod (Nat.xor (p+1) p) 67))))))
          (kd row D (ix (Nat.mod (Nat.xor (p+1) p) 67))) (ix (Nat.mod (Nat.xor (p+1) p) 67) :: js))
        (lp row next S D js f (Nat.xor (p+1) (Nat.pow 2 (ix (Nat.mod (Nat.xor (p+1) p) 67))))) false = true := h
      generalize ix (Nat.mod (Nat.xor (p+1) p) 67) = c at h
      obtain ⟨h1, h2⟩ := cond_and h
      by_cases e : i = c
      · subst e; exact h1
      · apply ih _ h2
        show ((p+1) ^^^ 2^c).testBit i = true
        rw [Nat.testBit_xor, hi, Nat.testBit_two_pow_of_ne (Ne.symm e)]; rfl
end

section
variable (m : Nat) (row : Nat → Nat) (n d : Nat) (leaf : List Nat → Bool) (skip : Nat → List Nat → Bool)

/-- With `L` rows after the next one, a child needs `L-d` candidates. -/
noncomputable def nd2 (ih : Nat → Nat → List Nat → Bool) (L S : Nat) (js : List Nat) (D : Nat) : Bool :=
  cond (fb (zn (Nat.sub L d) S (enough m S D (Nat.sub L d))) (lp row ih S D js n))
    (cond (Nat.ble (Nat.succ L) d) (skip (Nat.succ L) js) true) false
/-- `L` rows left, candidates `S`, chosen places `js` (latest first). Field `i` of `D`, which
starts at bit `64 + 64 i`, holds the places below `i` that are compatible with place `i` and
everything chosen. -/
noncomputable def dstage : Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool) (fun _ _ js => leaf js)
    (fun L ih S D js => fb D (nd2 m row n d skip ih L S js))
end

/-- Places of the located elements, if no element occurs twice. -/
theorem places {ps : List Nat} {S : Nat} {late : Nat → Prop} (wf : Nat → Nat) (w1 : ∀ b (h : b < ps.length), wf ps[b] ≤ 6) (w2 : ∀ x, late x → wf x + 1 ≤ 6) :
    ∀ r : List Nat, (∀ y ∈ r, (∃ b, ∃ h : b < ps.length, ps[b] = y ∧ S.testBit b = true) ∨ late y) →
      (∀ y, [y,y].Sublist r → ∀ b (h : b < ps.length), ps[b] ≠ y) →
      ∃ bs : List Nat, bs.Nodup ∧ (∀ b ∈ bs, ∃ h : b < ps.length, ps[b] ∈ r ∧ S.testBit b = true) ∧
        (r.map wf).sum + r.length ≤ 6*r.length + bs.length := by
  intro r
  induction r with
  | nil => intro _ _; exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | cons y r ih =>
    intro loc nd
    obtain ⟨bs, b1, b2, b3⟩ := ih (fun z hz => loc z (by simp [hz])) fun z hz => nd z (hz.cons _)
    rcases loc y (by simp) with ⟨b, hb, ey, sb⟩ | l
    · refine ⟨b::bs, List.nodup_cons.mpr ⟨?_, b1⟩, ?_, ?_⟩
      · intro h; obtain ⟨_, m, _⟩ := b2 b h
        rw [ey] at m
        exact nd y ((List.singleton_sublist.mpr m).cons_cons y) b hb ey
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨hb, by rw [ey]; simp, sb⟩
        · obtain ⟨h, m, s⟩ := b2 c hc; exact ⟨h, by simp [m], s⟩
      · have := w1 b hb; rw [ey] at this; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    · refine ⟨bs, b1, fun c hc => by obtain ⟨h, m, s⟩ := b2 c hc; exact ⟨h, by simp [m], s⟩, ?_⟩
      have := w2 y l; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem dstage_sound {sg : Nat → Nat} {k : Nat} {ps a0 : List Nat} {row : Nat → Nat}
    {n d need : Nat} {leaf : List Nat → Bool} {skip : Nat → List Nat → Bool}
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l) {late : Nat → Prop}
    (hm : ps.length < 63) (nd : ∀ i (_ : i < ps.length), sg ps[i] &&& twOf sg (ps[i]::a0) ≠ 0)
    (h2 : ∀ w (_ : w < ps.length), (∃ z, row w = 2^64 * z) ∧ ∀ i (_ : i < ps.length) b (_ : b < ps.length),
      sg ps[b] &&& (sg ps[i] &&& sg ps[w]) = 0 → (row w).testBit (64+64*i+b) = true)
    (size : ∀ x ∈ ps, bits k x = 6) (lsize : ∀ x, late x → bits k x + 1 ≤ 6)
    (hleaf : ∀ js : List Nat, (∀ j ∈ js, j < ps.length) → wt k (js.map (fun i => ps.getD i 0) ++ a0) = need + d → leaf js = true → Q (js.map (fun i => ps.getD i 0) ++ a0) → False)
    (hskip : ∀ L (js : List Nat), (∀ j ∈ js, j < ps.length) → L ≤ d → wt k (js.map (fun i => ps.getD i 0) ++ a0) + 6*L = need + d → skip L js = true →
      ∀ t, t.length = L → Q ((js.map (fun i => ps.getD i 0) ++ a0) ++ t) → (∀ x ∈ t, late x) →
        need ≤ wt k (js.map (fun i => ps.getD i 0) ++ a0) + wt k t → False) :
    ∀ L S D (js : List Nat), (∀ j ∈ js, j < ps.length) → S < 2^ps.length →
      (∀ i (_ : i < ps.length) b (_ : b < ps.length), b ≤ i → sg ps[b] &&& twOf sg (ps[i]::a0) = 0 →
        (∀ j (_ : j < ps.length), j ∈ js → sg ps[b] &&& (sg ps[i] &&& sg ps[j]) = 0) → D.testBit (64+64*i+b) = true) →
      wt k (js.map (fun i => ps.getD i 0) ++ a0) + 6*L = need + d →
      dstage ps.length row n d leaf skip L S D js = true →
      ∀ t, t.length = L → Q ((js.map (fun i => ps.getD i 0) ++ a0) ++ t) →
        (∀ x ∈ t, (∃ i, ∃ h : i < ps.length, ps[i] = x ∧ S.testBit i = true) ∨ late x) →
        need ≤ wt k (js.map (fun i => ps.getD i 0) ++ a0) + wt k t → False := by
  have bound : ∀ t : List Nat, (∀ x ∈ t, late x) → wt k t + t.length ≤ 6*t.length := by
    intro t ht
    induction t with
    | nil => simp [wt]
    | cons x t ih =>
      have a := ih (fun y hy => ht y (by simp [hy]))
      have b := lsize x (ht x (by simp))
      simp only [wt, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at a ⊢; omega
  intro L
  induction L with
  | zero =>
    intro S D js hjs _ _ w h t len hQ _ _
    have : t = [] := List.eq_nil_of_length_eq_zero len
    subst t
    exact hleaf js hjs (by simpa using w) h (by simpa using hQ)
  | succ L ih =>
    intro S D js hjs hS hD w h t len hQ loc hw
    have h : cond (fb (zn (L-d) S (enough ps.length S D (L-d))) (lp row (dstage ps.length row n d leaf skip L) S D js n))
      (cond (Nat.ble (Nat.succ L) d) (skip (Nat.succ L) js) true) false = true := by rw [fb_eq]; exact h
    rw [fb_eq] at h
    obtain ⟨hl, h⟩ := cond_and h
    by_cases ex : ∃ x ∈ t, ∃ i, ∃ h : i < ps.length, ps[i] = x ∧ S.testBit i = true
    · obtain ⟨u, x, v, i, rfl, ⟨hi, hx, hb⟩, rest⟩ := pick (fun x i => ∃ h : i < ps.length, ps[i] = x ∧ S.testBit i = true) late t loc ex
      have ei : ps.getD i 0 = x := by rw [← hx]; simp [List.getD_eq_getElem?_getD, hi]
      have ec : (i::js).map (fun i => ps.getD i 0) ++ a0 = x :: (js.map (fun i => ps.getD i 0) ++ a0) := by
        rw [List.map_cons, ei]; rfl
      have pr : ((js.map (fun i => ps.getD i 0) ++ a0) ++ (u ++ x :: v)).Perm (((i::js).map (fun i => ps.getD i 0) ++ a0) ++ (u ++ v)) := by
        rw [ec]
        refine List.Perm.trans (List.Perm.append_left _ List.perm_middle) ?_
        exact List.perm_middle
      have hQ' := perm pr hQ
      have sz := size x (hx ▸ List.getElem_mem hi)
      have wx : wt k ((i::js).map (fun i => ps.getD i 0) ++ a0) = bits k x + wt k (js.map (fun i => ps.getD i 0) ++ a0) := by rw [ec]; simp [wt]
      have wt' : wt k (u ++ x :: v) = bits k x + wt k (u ++ v) := by simp [wt]; omega
      have hjs' : ∀ j ∈ i::js, j < ps.length := by
        intro j hj; rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact hjs j hj
      have lenR : (u ++ v).length = L := by simp at len ⊢; omega
      have loc' : ∀ y ∈ u ++ v, (∃ b, ∃ h : b < ps.length, ps[b] = y ∧ (S &&& (D >>> (64+64*i))).testBit b = true) ∨ late y := by
        intro y hy
        rcases rest y hy with ⟨b, le, hb', ey, sb⟩ | l
        · refine Or.inl ⟨b, hb', ey, ?_⟩
          have z3 : ∀ z, [z].Sublist (js.map (fun i => ps.getD i 0) ++ a0) → sg y &&& (sg x &&& sg z) = 0 := by
            intro z hz
            rw [ec] at hQ'
            have := tri hQ' x z y (by
              have s := (hz.cons_cons x).append (List.singleton_sublist.mpr hy); simpa using s)
            rw [Nat.and_comm]; exact this
          have pre : sg ps[b] &&& twOf sg (ps[i]::a0) = 0 := by
            rw [ey, hx]
            have hQ2 : Q (js.map (fun i => ps.getD i 0) ++ ((x::a0) ++ (u++v))) := by
              refine perm ?_ hQ'; rw [ec]
              simpa using (List.perm_middle (a := x) (l₁ := js.map (fun i => ps.getD i 0)) (l₂ := a0 ++ (u ++ v))).symm
            have t2 : Tri sg ((x::a0) ++ (u++v)) := fun p q r s => tri hQ2 p q r (s.trans (List.sublist_append_right _ _))
            exact disjoint_two sg t2 hy
          rw [Nat.testBit_and, sb, Nat.testBit_shiftRight, hD i hi b hb' le pre]; rfl
          intro j hjl hj
          rw [ey, hx]; apply z3
          rw [List.singleton_sublist]; apply List.mem_append_left
          exact List.mem_map.mpr ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hjl]⟩
        · exact Or.inr l
      -- the child was searched
      have go : dstage ps.length row n d leaf skip L (S &&& (D >>> (64+64*i))) (kd row D i) (i::js) = true := by
        refine lp_sound _ _ _ _ _ _ _ hl i ?_
        rw [zn_eq]; split
        · exact hb
        · obtain ⟨bs, b1, b2, b3⟩ := places (ps := ps) (S := S &&& (D >>> (64+64*i))) (late := late) (bits k)
            (fun b h => by rw [size _ (List.getElem_mem h)]) lsize (u++v) loc' (by
              intro y hy b hb' e
              obtain ⟨z, hz⟩ := hy.exists_perm_append
              have hQ2 : Q ((js.map (fun i => ps.getD i 0) ++ ((y::a0) ++ [y])) ++ (x::z)) := by
                refine perm ?_ hQ
                simp only [List.append_assoc]
                refine List.Perm.append_left _ ?_
                refine (List.Perm.append_left a0 (List.perm_middle.trans (hz.cons x))).trans ?_
                rw [List.perm_iff_count]; intro c
                simp only [List.count_append, List.count_cons, List.count_nil]; omega
              have t2 : Tri sg ((y::a0) ++ [y]) := fun p q r s => tri hQ2 p q r
                (s.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)))
              exact nd b hb' (by rw [e]; exact disjoint_two sg t2 (by simp)))
          refine enough_bit hm hS hi hb bs b1 ?_ ?_
          · intro b h
            obtain ⟨b4, _, b5⟩ := b2 b h
            rw [Nat.testBit_and, Nat.testBit_shiftRight] at b5
            simp only [Bool.and_eq_true] at b5
            exact ⟨b4, b5.1, b5.2⟩
          · rw [lenR] at b3
            have : wt k (u++v) = ((u++v).map (bits k)).sum := rfl
            rw [← this] at b3
            rw [Nat.mul_succ] at w; omega
      have lS : S &&& (D >>> (64+64*i)) < 2^ps.length := Nat.lt_of_le_of_lt Nat.and_le_left hS
      refine ih _ _ (i::js) hjs' lS ?_ ?_ go (u++v) lenR hQ' loc' (by omega)
      · intro i' hi' b hb' le pre cmp
        obtain ⟨⟨z, hz⟩, r⟩ := h2 i hi
        have o := hD i' hi' b hb' le pre fun j hj hm => cmp j hj (by simp [hm])
        have r := r i' hi' b hb' (cmp i hi (by simp))
        have dv : ∃ y, D &&& row i = 2^64 * y := by
          refine ⟨(D >>> 64) &&& z, ?_⟩
          apply Nat.eq_of_testBit_eq; intro c
          rw [hz, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_and, Nat.testBit_shiftRight]
          by_cases e : 64 ≤ c
          · rw [show 64 + (c - 64) = c by omega]; simp [e]
          · simp [e]
        obtain ⟨y, hy⟩ := dv
        have both : (D &&& row i).testBit (64+64*i'+b) = true := by rw [Nat.testBit_and, o, r]; rfl
        show ((D &&& row i) + (D &&& row i) % 2305843009213693951).testBit _ = true
        have sl : (D &&& row i) % 2305843009213693951 < 2^64 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)
        revert sl; generalize (D &&& row i) % 2305843009213693951 = salt; intro sl
        rw [hy] at both ⊢
        rw [Nat.add_comm, split_bit sl, ite_eq_right (by omega)]
        rw [Nat.testBit_two_pow_mul] at both
        simp only [Bool.and_eq_true] at both; exact both.2
      · rw [wx]; rw [Nat.mul_succ] at w; omega
    · have all : ∀ x ∈ t, late x := fun x hx => (loc x hx).resolve_left (fun l => ex ⟨x, hx, l⟩)
      have b := bound t all
      rw [len] at b
      have le : L+1 ≤ d := by omega
      rw [show Nat.ble (Nat.succ L) d = true from Nat.ble_eq_true_of_le le] at h
      exact hskip (L+1) js hjs le w h t len hQ all hw

/-- Fields of width `m` from bit 64 on, given by `f`. -/
noncomputable def bld (m : Nat) (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i r => Nat.add r (Nat.mul (f i) (Nat.pow 2 (Nat.add 64 (Nat.mul m i)))))

theorem bld_spec {m : Nat} {f : Nat → Nat} : ∀ n, (∀ i < n, f i < 2^m) →
    bld m f n < 2^(64+m*n) ∧ (∃ z, bld m f n = 2^64 * z) ∧ ∀ i < n, ∀ b < m, (bld m f n).testBit (64+m*i+b) = (f i).testBit b := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Nat.pow_pos (by omega), ⟨0, rfl⟩, by simp⟩
  | succ n ih =>
    intro hf
    obtain ⟨a, ⟨z, hz⟩, c⟩ := ih fun i hi => hf i (by omega)
    have e : bld m f (n+1) = bld m f n + 2^(64+m*n) * f n := by
      show bld m f n + f n * 2^(64+m*n) = _; rw [Nat.mul_comm (f n)]
    have fn := hf n (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have := Nat.mul_le_mul_left (2^(64+m*n)) fn
      rw [Nat.succ_eq_add_one, Nat.mul_succ, ← Nat.pow_add] at this
      rw [e, show 64+m*(n+1) = 64+m*n + m by rw [Nat.mul_succ]; omega]; omega
    · refine ⟨z + 2^(m*n) * f n, ?_⟩
      rw [e, hz, Nat.mul_add (2^64), ← Nat.mul_assoc, ← Nat.pow_add]
    · intro i hi b hb
      rw [e, split_bit a]
      by_cases l : i < n
      · have := Nat.mul_le_mul_left m (show i+1 ≤ n by omega)
        rw [Nat.mul_succ] at this
        rw [ite_eq_left (by omega)]; exact c i l b hb
      · have : i = n := by omega
        subst this
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ### completing a prefix -/

section
variable (q k P R H X on tw : Nat) (a : List Nat)
/-- Places up to `i` that are compatible with the prefix and the row at place `i`. -/
noncomputable def pm (i : Nat) : Nat :=
  Nat.mod (av q P R H (Nat.lor tw (Nat.land on (fld (Nat.succ q) P i)))) (Nat.pow 2 (Nat.succ i))
/-- Places that are compatible with the rows at places `i` and `j`. -/
noncomputable def qm (i j : Nat) : Nat := av q P R H (Nat.land (fld (Nat.succ q) P i) (fld (Nat.succ q) P j))
noncomputable def rowsOf : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) a (fun i _ r => List.cons (fld k X i) r)
end

/-- Bit `i` of field `i`. -/
noncomputable def diag (m : Nat) : Nat := bld 64 (Nat.pow 2) m

/-- All completions of a prefix by rows of size at most 6. -/
noncomputable def lightD (sg : Nat → Nat) (k q B G : Nat) (fd : Nat → Nat) (need : Nat) (leaf : Nat → List Nat → Bool)
    (six : Pool) (rest : List Pool) (code : Nat) : Bool :=
  dec k 17 code fun a => force (wt k a) fun w => force (Nat.sub 16 a.length) fun L =>
    cond (Nat.ble need (Nat.add w (Nat.mul 6 L)))
      (force (onOf sg a) fun on => force (twOf sg a) fun tw =>
       force (Nat.sub (Nat.add w (Nat.mul 6 L)) need) fun d =>
       force (next six.P six.R six.H tw (Nat.mul B (Nat.succ six.n))) fun S =>
       repack B G fd k (2^k) six.n six.P six.X (fun m P R X => force (Nat.mul R (2^q)) fun H => cond (Nat.blt m 63)
          (fb (bld 64 (pm q P R H on tw) m) fun D => cond (Nat.beq (Nat.land D (diag m)) 0) (dstage m (fun w => bld 64 (fun i => qm q P R H i w) m) (Nat.add m 2) d (fun js => leaf d (rowsOf k X a js))
            (fun L js => stages k B G fd leaf rest d L (onOf sg (rowsOf k X a js)) (twOf sg (rowsOf k X a js)) (rowsOf k X a js))
            L (Nat.sub (Nat.pow 2 m) 1) D List.nil) false) false) (Nat.add six.n 2) S 0 0 0 0) true

theorem lightD_sound {sg : Nat → Nat} {k q : Nat} (hq : 63 ≤ q) (hk : 1 ≤ k)
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l)
    (small : ∀ {l}, Q l → ∀ x ∈ l, sg x < 2^q ∧ x < 2^k)
    {fd : Nat → Nat} {need : Nat} {leaf : Nat → List Nat → Bool}
    (hleaf : ∀ d a, wt k a = need + d → leaf d a = true → Q a → False)
    {six : Pool} {rest : List Pool} (ch : Chain sg q k (six::rest) 0) (a t : List Nat)
    (h : lightD sg k q (q+1) (2^(q+1)) fd need leaf six rest (codeOf k a) = true)
    (len : a.length + t.length = 16) (hQ : Q (a ++ t)) (le6 : ∀ x ∈ t, bits k x ≤ 6)
    (hw : need ≤ wt k a + wt k t) : False := by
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
  try simp only [force_eq] at h4
  obtain ⟨hm, h4⟩ := cond_and h4
  have hm63 : l.length < 63 := Nat.le_of_ble_eq_true hm
  have hm : l.length < q := by omega
  rw [fb_eq] at h4
  obtain ⟨hd, h4⟩ := cond_and h4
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
  have B0 := bld_spec (m := 64) (f := pm q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) (onOf sg a) (twOf sg a)) l.length
    (fun i _ => Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (avl _)) p64)
  have pmb : ∀ i (hi : i < l.length) b (hb : b < l.length), b ≤ i → sg l[b] &&& twOf sg (l[i]::a) = 0 →
      (bld 64 (pm q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) (onOf sg a) (twOf sg a)) l.length).testBit (64+64*i+b) = true := by
    intro i hi b hb bi z
    obtain ⟨_, _, a3⟩ := B0
    refine (a3 i hi b (by omega)).trans ?_
    show (av q _ _ _ _ % 2^(i+1)).testBit b = true
    rw [Nat.testBit_mod_two_pow, G i hi]
    have T : Nat.lor (twOf sg a) (Nat.land (onOf sg a) (sg l[i])) < 2^q :=
      Nat.or_lt_two_pow lt (Nat.lt_of_le_of_lt Nat.and_le_left o)
    rw [avb _ T b hb z]; simp; omega
  refine dstage_sound (sg := sg) (k := k) (ps := l) (a0 := a) (need := need) perm tri
    (late := fun x => x < 2^k ∧ bits k x + 0 + 1 ≤ 6) hm63 ?_ ?_ (fun x hx => by have := hs x (h2 x hx); omega) (fun x hx => by have := hx.2; omega)
    ?_ ?_ _ _ _ [] (by simp) (by show 2^l.length - 1 < _; omega) ?_ ?_ h4 t rfl (by simpa using hQ) ?_ (by simpa using hw)
  · intro i hi z
    have a1 := pmb i hi i hi (Nat.le_refl i) z
    have b : (diag l.length).testBit (64+64*i+i) = true := by
      refine (bld_spec (m := 64) (f := Nat.pow 2) l.length (fun j hj => Nat.lt_trans (Nat.pow_lt_pow_right (by omega) hj) p64)).2.2 i hi i (by omega) |>.trans ?_
      exact Nat.testBit_two_pow_self
    have c := congrArg (fun x => Nat.testBit x (64+64*i+i)) hd
    have c : ((bld 64 (pm q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) (onOf sg a) (twOf sg a)) l.length) &&& diag l.length).testBit (64+64*i+i) = Nat.testBit 0 (64+64*i+i) := c
    rw [Nat.testBit_and, a1, b] at c; simp at c
  · intro w hl
    obtain ⟨_, a2, a3⟩ := bld_spec (m := 64) (f := fun i => qm q (pack (q+1) (l.map sg)) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) i w) l.length
      (fun i _ => Nat.lt_trans (avl _) p64)
    refine ⟨a2, fun i hi b hb z => ?_⟩
    refine (a3 i hi b (by omega)).trans ?_
    show (av q _ _ _ (Nat.land _ _)).testBit b = true
    rw [G i hi, G w hl]
    exact avb _ (Nat.lt_of_le_of_lt Nat.and_le_left (hp.sig _ (h2 _ (List.getElem_mem hi)))) b hb z
  · intro js hjs w h
    rw [rw1 js hjs] at h
    exact hleaf _ _ w h
  · intro L' js hjs le1 w' h' t' len' hQ' late' hw'
    rw [rw1 js hjs] at h'
    exact stages_sound (by omega) perm tri sm hleaf rest 0 _ L' _ ch le1 (by omega) h' t' len' hQ' late' hw'
  · intro i hi b hb bi z _; exact pmb i hi b hb bi z
  · show wt k a + 6*t.length = need + (wt k a + 6*t.length - need); omega
  · intro x hx
    have b := le6 x hx
    have f := (small hQ x (List.mem_append_right _ hx)).2
    by_cases eq : bits k x = 6
    · left
      have z := disjoint_two sg (tri hQ) hx
      obtain ⟨i, hi⟩ := hp.start (by omega) lt (hc x f eq) z
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (h3 x i hi)
      refine ⟨j, hj, e, ?_⟩
      show (2^l.length - 1).testBit j = true
      rw [Nat.testBit_two_pow_sub_one]; simpa using hj
    · right; exact ⟨f, by omega⟩

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
