import LeapsInBounds.Proofs.Zarankiewicz17.PopE

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
The search over rows of size 6, with capped groups. Candidates that contain the same four
columns form a group: at most two of them can be chosen, or one if an earlier row contains
the four columns. If `c` candidates are needed and some groups together allow fewer than
`c`, then a candidate outside these groups is chosen. So only those need to be tried.
-/
namespace Karp
open Z17Core.Rect (bits)

/-- A number from bit 64 on, with a hash in the low 64 bits. -/
noncomputable def tag64 (A : Nat) : Nat := Nat.add (Nat.mul A 18446744073709551616) (Nat.mod A 2305843009213693951)
theorem tag64_bit (A b : Nat) : (tag64 A).testBit (64+b) = A.testBit b := by
  have lt : A % 2305843009213693951 < 2^64 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)
  have e : tag64 A = A % 2305843009213693951 + 2^64 * A := by
    show A * 18446744073709551616 + A % 2305843009213693951 = _
    rw [Nat.mul_comm A, show (2:Nat)^64 = 18446744073709551616 by decide, Nat.add_comm]
  rw [e, split_bit lt, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ### choosing groups -/

section
variable (q J O : Nat) (tx : Nat → Nat) (K : Nat → Bool)
/-- Field `t+1` of `J` lists the candidates in group `t`. Field 0 is a tag: the kernel hashes the
low 64 bits, and without it the counts of most rounds end in zeros. Any count is sound. -/
noncomputable def gcount (B : Nat) : Nat := Nat.shiftRight (pcnt (Nat.land J (Nat.mul B (rep 64 (Nat.succ q)))) 6 (Nat.succ q)) 64
/-- Groups with cap one count double. If only one more row is allowed, no others count. -/
noncomputable def gscore (M room C : Nat) : Nat := zn (Nat.sub room 1) (Nat.mul 2 (Nat.land C M)) (Nat.add C (Nat.land C M))

noncomputable def gl5 (ih : List Nat → Nat → Nat → Bool) (ts : List Nat) (B t room : Nat) : Bool :=
  fb (Nat.xor B (Nat.land B (Nat.shiftRight J (Nat.add 64 (Nat.mul 64 t))))) (ih ts room)
noncomputable def gl4 (ih : List Nat → Nat → Nat → Bool) (ts : List Nat) (room B t c : Nat) : Bool :=
  cond (Nat.ble c room) (fb (Nat.sub room c) (gl5 J ih ts B t)) (K B)
noncomputable def gl3 (ih : List Nat → Nat → Nat → Bool) (ts : List Nat) (room B t : Nat) : Bool :=
  fb (Nat.sub 2 (Nat.mod (Nat.shiftRight O (Nat.add 64 (Nat.mul 64 t))) 2)) (gl4 J K ih ts room B t)
noncomputable def gl2 (ih : List Nat → Nat → Nat → Bool) (ts : List Nat) (room B F : Nat) (r : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) r (fun p _ => fb (tx (Nat.xor F p)) (gl3 J O K ih ts room B)) F
/-- Take a group with at least the first score in `ts`. Otherwise go on to the next score. -/
noncomputable def gl1 (ih : List Nat → Nat → Nat → Bool) (room B C : Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) (K B) (fun s ts r => gl2 J O tx K ih (List.cons s ts) room B (over 64 q C s) r)
noncomputable def gl (M : Nat) : Nat → List Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat → Bool) (fun _ _ B => K B)
    (fun _ ih ts room B => Nat.rec (motive := fun _ => Bool) (K B) (fun _ _ => gl1 q J O tx K ih room B (gscore M room (gcount q J B)) ts) (Nat.mul room B))

theorem filter_split (l : List Nat) (p r : Nat → Bool) :
    (l.filter p).length ≤ (l.filter fun b => p b && !r b).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.filter_cons]; cases p b <;> cases r b <;> simp <;> omega

theorem gl_sound {M : Nat} {bs : List Nat} (small : ∀ b ∈ bs, b < 64)
    (two : ∀ t, (bs.filter fun b => J.testBit (64+64*t+b)).length ≤ 2)
    (one : ∀ t, O.testBit (64+64*t) = true → (bs.filter fun b => J.testBit (64+64*t+b)).length ≤ 1) :
    ∀ f ts room B, gl q J O tx K M f ts room B = true → room < (bs.filter fun b => B.testBit b).length →
      ∃ B', K B' = true ∧ ∃ b ∈ bs, B'.testBit b = true := by
  have fin : ∀ B room, K B = true → room < (bs.filter fun b => B.testBit b).length → ∃ B', K B' = true ∧ ∃ b ∈ bs, B'.testBit b = true := by
    intro B room h lt
    obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    obtain ⟨a, c⟩ := List.mem_filter.mp hb
    exact ⟨B, h, b, a, c⟩
  intro f
  induction f with
  | zero => intro ts room B h lt; exact fin B room h lt
  | succ f ih =>
    intro ts room B h lt
    replace h : Nat.rec (motive := fun _ => Bool) (K B) (fun _ _ => gl1 q J O tx K (gl q J O tx K M f) room B (gscore M room (gcount q J B)) ts) (Nat.mul room B) = true := h
    generalize Nat.mul room B = z at h
    cases z with
    | zero => exact fin B room h lt
    | succ z =>
      replace h : gl1 q J O tx K (gl q J O tx K M f) room B (gscore M room (gcount q J B)) ts = true := h
      generalize gscore M room (gcount q J B) = C at h
      induction ts with
      | nil => exact fin B room h lt
      | cons s ts iht =>
        replace h : gl2 J O tx K (gl q J O tx K M f) (s::ts) room B (over 64 q C s) (gl1 q J O tx K (gl q J O tx K M f) room B C ts) = true := h
        generalize over 64 q C s = F at h
        cases F with
        | zero => exact iht h
        | succ p =>
          replace h : gl3 J O K (gl q J O tx K M f) (s::ts) room B (tx (Nat.xor (p+1) p)) = true := h
          generalize tx (Nat.xor (p+1) p) = t at h
          replace h : cond (Nat.ble (2 - (O >>> (64+64*t)) % 2) room) (gl q J O tx K M f (s::ts) (room - (2 - (O >>> (64+64*t)) % 2)) (B ^^^ (B &&& (J >>> (64+64*t))))) (K B) = true := h
          cases c : Nat.ble (2 - (O >>> (64+64*t)) % 2) room with
          | false => rw [c] at h; exact fin B room h lt
          | true =>
            rw [c] at h
            have c := Nat.le_of_ble_eq_true c
            refine ih _ _ _ h ?_
            have cap : (bs.filter fun b => J.testBit (64+64*t+b)).length ≤ 2 - (O >>> (64+64*t)) % 2 := by
              have b : O.testBit (64+64*t) = decide ((O >>> (64+64*t)) % 2 = 1) := by
                rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
              have t2 := two t
              rcases Nat.mod_two_eq_zero_or_one (O >>> (64+64*t)) with e | e
              · omega
              · have := one t (by rw [b, e]; rfl); omega
            have e : ∀ b, (B ^^^ (B &&& (J >>> (64+64*t)))).testBit b = (B.testBit b && !J.testBit (64+64*t+b)) := by
              intro b
              rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]; cases B.testBit b <;> cases J.testBit (64+64*t+b) <;> rfl
            have sp := filter_split bs (fun b => B.testBit b) (fun b => J.testBit (64+64*t+b))
            rw [show (bs.filter fun b => (B ^^^ (B &&& (J >>> (64+64*t)))).testBit b) = bs.filter fun b => B.testBit b && !J.testBit (64+64*t+b) from
              List.filter_congr fun b _ => e b]
            omega
end

/-! ### the search -/

section
variable (row W : Nat → Nat) (next : Nat → Nat → Nat → List Nat → Bool) (r D O : Nat) (js : List Nat)
/-- `S` has at least `r` elements. -/
noncomputable def atl (r S : Nat) : Bool := Nat.ble r (pcnt S 6 1)
theorem atl_le {r S : Nat} (hS : S < 2^64) (bs : List Nat) (nd : bs.Nodup) (h : ∀ b ∈ bs, b < 64 ∧ S.testBit b = true) (le : r ≤ bs.length) : atl r S = true := by
  obtain ⟨cs, c1, c2, c3⟩ := pcnt_eq (X := S) 6 1 (by simpa using hS)
  have a := c3 0 (by omega)
  have b := count_ge (p := fun b => S.testBit (2^6*0+b)) (n := 2^6) bs nd (fun b hb => by obtain ⟨h1, h2⟩ := h b hb; exact ⟨h1, by simpa using h2⟩)
  rw [← a] at b
  obtain ⟨c, rfl⟩ : ∃ c, cs = [c] := by
    match cs, c1 with
    | [c], _ => exact ⟨c, rfl⟩
  have b : bs.length ≤ c := by simpa using b
  apply Nat.ble_eq_true_of_le
  rw [c2]; simp [pack]; omega
noncomputable def lq4 (ih : Nat → Nat → Bool) (C i S : Nat) : Bool := fb (Nat.xor C (Nat.pow 2 i)) fun C => ih C S
noncomputable def lq3 (S' i D' : Nat) : Bool := fb (tag64 (Nat.lor (Nat.shiftRight O 64) (W i))) fun O' => next S' D' O' (List.cons i js)
noncomputable def lq2 (ih : Nat → Nat → Bool) (C S i S' : Nat) : Bool :=
  cond (cond (atl r S') (fb (kd row D i) (lq3 W next O js S' i)) true) (fb (Nat.xor S (Nat.land S (Nat.pow 2 i))) (lq4 ih C i)) false
noncomputable def lq1 (ih : Nat → Nat → Bool) (C S i : Nat) : Bool :=
  fb (Nat.land S (Nat.shiftRight D (Nat.add 64 (Nat.mul 64 i)))) (lq2 row W next r D O js ih C S i)
/-- Try the places in `C`. A place that was tried is no longer a candidate. -/
noncomputable def lq : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih C S => Nat.rec (motive := fun _ => Bool) true (fun p _ => fb (ix (Nat.mod (Nat.xor C p) 67)) (lq1 row W next r D O js ih C S)) C)

theorem lq1_eq (ih : Nat → Nat → Bool) (C S i : Nat) : lq1 row W next r D O js ih C S i =
    cond (cond (atl r (S &&& (D >>> (64+64*i)))) (next (S &&& (D >>> (64+64*i))) (kd row D i) (tag64 ((O >>> 64) ||| W i)) (i::js)) true) (ih (C ^^^ 2^i) (S ^^^ (S &&& 2^i))) false := by
  unfold lq1; rw [fb_eq]; unfold lq2; rw [fb_eq, fb_eq]; unfold lq3; rw [fb_eq]; unfold lq4; rw [fb_eq]; rfl
theorem lq_zero (f S : Nat) : lq row W next r D O js (f+1) 0 S = true := rfl
theorem lq_step (f p S : Nat) : lq row W next r D O js (f+1) (p+1) S =
    fb (ix (Nat.mod (Nat.xor (Nat.succ p) p) 67)) (lq1 row W next r D O js (lq row W next r D O js f) (Nat.succ p) S) := rfl
theorem lq_succ (f p S : Nat) : lq row W next r D O js (f+1) (p+1) S =
    lq1 row W next r D O js (lq row W next r D O js f) (p+1) S (ix (Nat.mod (Nat.xor (p+1) p) 67)) := by
  rw [lq_step, fb_eq]

theorem lq_sound {bs : List Nat} {m : Nat} : ∀ f C S, S < 2^m → lq row W next r D O js f C S = true → (∃ b ∈ bs, C.testBit b = true) →
    ∃ i ∈ bs, ∃ S0, (atl r (S0 &&& (D >>> (64+64*i))) = true → next (S0 &&& (D >>> (64+64*i))) (kd row D i) (tag64 ((O >>> 64) ||| W i)) (i::js) = true) ∧ S0 < 2^m ∧
      ∀ b ∈ bs, b ≠ i → S.testBit b = true → S0.testBit b = true := by
  intro f
  induction f with
  | zero => intro C S _ h; simp [lq] at h
  | succ f ih =>
    intro C S lS h ex
    cases C with
    | zero => obtain ⟨b, _, hb⟩ := ex; simp at hb
    | succ p =>
      rw [lq_succ] at h
      generalize ix (Nat.mod (Nat.xor (p+1) p) 67) = i at h
      rw [lq1_eq] at h
      obtain ⟨h1, h2⟩ := cond_and h
      by_cases mi : i ∈ bs
      · exact ⟨i, mi, S, fun e => by rw [e] at h1; exact h1, lS, fun b _ _ h => h⟩
      · have keep : ∀ X b, b ∈ bs → X.testBit b = true → (X ^^^ 2^i).testBit b = true := by
          intro X b hb hX
          have ne : i ≠ b := fun e => mi (e ▸ hb)
          rw [Nat.testBit_xor, hX, Nat.testBit_two_pow_of_ne ne]; rfl
        have keep2 : ∀ b, b ∈ bs → S.testBit b = true → (S ^^^ (S &&& 2^i)).testBit b = true := by
          intro b hb hX
          have ne : i ≠ b := fun e => mi (e ▸ hb)
          rw [Nat.testBit_xor, Nat.testBit_and, hX, Nat.testBit_two_pow_of_ne ne]; rfl
        obtain ⟨b, mb, hb⟩ := ex
        have l2 : S ^^^ (S &&& 2^i) < 2^m := Nat.xor_lt_two_pow lS (Nat.lt_of_le_of_lt Nat.and_le_left lS)
        obtain ⟨j, mj, S0, g1, g0, g2⟩ := ih _ _ l2 h2 ⟨b, mb, keep _ b mb hb⟩
        exact ⟨j, mj, S0, g1, g0, fun b hb ne hS => g2 b hb ne (keep2 b hb hS)⟩
end

/-- `enough` with the tag of `D` as an extra lowest field, which keeps the hashes of the counts apart. -/
noncomputable def enough2 (m S D t : Nat) : Nat :=
  Nat.land S (dens 63 (Nat.land (Nat.add (Nat.shiftRight (pop64 (Nat.succ m) (Nat.land D (Nat.mul S (ones 64 (Nat.succ m))))) 64)
    (Nat.mul (Nat.sub 9223372036854775808 t) (ones 64 m))) (Nat.mul (ones 64 m) 9223372036854775808)))
theorem enough2_lt {m S D t : Nat} (hS : S < 2^m) : enough2 m S D t < 2^m := Nat.lt_of_le_of_lt Nat.and_le_left hS

theorem enough2_bit {m S D t i : Nat} (hm : m < 63) (hS : S < 2^m) (hi : i < m) (si : S.testBit i = true)
    (bs : List Nat) (nd : bs.Nodup) (hb : ∀ b ∈ bs, b < m ∧ S.testBit b = true ∧ D.testBit (64+64*i+b) = true) (le : t ≤ bs.length) :
    (enough2 m S D t).testBit i = true := by
  have s64 : S < 2^64 := Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega))
  let X := Nat.land D (Nat.mul S (ones 64 (m+1)))
  have Xb : ∀ b, X.testBit b = (D.testBit b && (decide (b/64 < m+1) && S.testBit (b%64))) := by
    intro b; show (D &&& (S * ones 64 (m+1))).testBit b = _
    rw [Nat.testBit_and]; congr 1
    have := rep_bit s64 (by omega) (m+1) b; exact this
  have Xl : X < 2^(64*(m+1)) := by
    apply Nat.lt_pow_two_of_testBit; intro b hb
    rw [Xb]; have : ¬ b/64 < m+1 := by omega
    simp [this]
  obtain ⟨ds, d1, d2, d3⟩ := pop64_eq Xl
  obtain ⟨c0, cs, rfl⟩ : ∃ c0 cs, ds = c0::cs := by cases ds with
    | nil => simp at d1
    | cons c0 cs => exact ⟨c0, cs, rfl⟩
  have c1 : cs.length = m := by simpa using d1
  have c00 : c0 ≤ 64 := by have := (d3 0 (by omega)).2; simpa using this
  have c2 : pop64 (m+1) X >>> 64 = pack 64 cs := by
    rw [d2]
    have := Nat.add_mul_div_left c0 (pack 64 cs) (Nat.pow_pos (n := 64) (by omega : 0 < 2))
    rw [pack, Nat.shiftRight_eq_div_pow, this, Nat.div_eq_of_lt (Nat.lt_of_le_of_lt c00 (by decide)), Nat.zero_add]
  have c3 : ∀ i < m, cs.getD i 0 = seg (bitsOf (64*(m+1)) X) (64*(i+1)) 64 ∧ cs.getD i 0 ≤ 64 := fun i hi => by
    have := d3 (i+1) (by omega); simpa using this
  have c := (c3 i hi).1
  have ge := seg_ge (n := 64*(m+1)) (X := X) (i := i+1) (by omega) bs nd (by
    intro b h; obtain ⟨b1, b2, b3⟩ := hb b h
    refine ⟨by omega, ?_⟩
    rw [Xb, show (64*(i+1)+b)/64 = i+1 by omega, show (64*(i+1)+b)%64 = b by omega, b2, show 64*(i+1)+b = 64+64*i+b by omega, b3]; simp; omega)
  rw [← c] at ge
  have ht : t ≤ 9223372036854775808 := by have := (c3 i hi).2; omega
  -- add the distance to the threshold: the top bit of a field tells whether its count is large enough
  have add : ∀ (l : List Nat) (v : Nat), pack 64 l + v * ones 64 l.length = pack 64 (l.map (· + v)) := by
    intro l v
    induction l with
    | nil => simp [pack, ones]
    | cons x l ih => simp only [pack, List.length_cons, ones, List.map_cons, ← ih, Nat.mul_add, Nat.mul_one]; rw [Nat.mul_left_comm v]; omega
  obtain ⟨e, e1, e2, y, y1, y2⟩ := gather (q := 63) m (pack 64 (cs.map (· + (9223372036854775808 - t))))
  have E : enough2 m S D t = S &&& (((pack 64 (cs.map (· + (9223372036854775808 - t))) &&& (ones 64 m * 2^63)) >>> 63) % (2^63 - 1)) := by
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
variable (m q J : Nat) (tx row W : Nat → Nat) (n d : Nat) (ts : List Nat) (leaf : List Nat → Bool) (skip : Nat → List Nat → Bool)
noncomputable def gsB (ih : Nat → Nat → Nat → List Nat → Bool) (r D O : Nat) (js : List Nat) (A B : Nat) : Bool := lq row W ih r D O js n B A
noncomputable def gsN (ih : Nat → Nat → Nat → List Nat → Bool) (L D O : Nat) (js : List Nat) (A : Nat) : Bool :=
  cond (Nat.ble (Nat.succ L) d)
    (cond (gsB row W n ih (Nat.sub L d) D O js A A) (skip (Nat.succ L) js) false)
    (gl q J O tx (gsB row W n ih (Nat.sub L d) D O js A) (Nat.mul (Nat.shiftRight O 64) 255) 60 ts (Nat.sub L d) A)
/-- `L` rows left. At most `d` of them are smaller than 6. -/
noncomputable def gst : Nat → Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ js => leaf js)
    (fun L ih S D O js => fb (zn (Nat.sub L d) S (enough2 m S D (Nat.sub L d))) (gsN q J tx row W n d ts skip ih L D O js))
end

/-- Places of the rows in `r`, in the same order. -/
theorem places' {ps : List Nat} {S : Nat} {late : Nat → Prop} (wf : Nat → Nat) (w1 : ∀ b (h : b < ps.length), wf ps[b] ≤ 6) (w2 : ∀ x, late x → wf x + 1 ≤ 6) :
    ∀ r : List Nat, (∀ y ∈ r, (∃ b, ∃ h : b < ps.length, ps[b] = y ∧ S.testBit b = true) ∨ late y) →
      ∃ bs : List Nat, (bs.map fun b => ps.getD b 0).Sublist r ∧ (∀ b ∈ bs, b < ps.length ∧ S.testBit b = true) ∧
        (∀ y ∈ r, (∃ b ∈ bs, ps.getD b 0 = y) ∨ late y) ∧ (r.map wf).sum + r.length ≤ 6*r.length + bs.length := by
  intro r
  induction r with
  | nil => intro _; exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons y r ih =>
    intro loc
    obtain ⟨bs, b1, b2, b3, b4⟩ := ih fun z hz => loc z (by simp [hz])
    rcases loc y (by simp) with ⟨b, hb, ey, sb⟩ | l
    · have g : ps.getD b 0 = y := by rw [← ey]; simp [List.getD_eq_getElem?_getD, hb]
      refine ⟨b::bs, by rw [List.map_cons, g]; exact b1.cons_cons y, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨hb, sb⟩
        · exact b2 c hc
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl ⟨b, by simp, g⟩
        · rcases b3 z hz with ⟨c, hc, e⟩ | l
          · exact Or.inl ⟨c, by simp [hc], e⟩
          · exact Or.inr l
      · have := w1 b hb; rw [ey] at this; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    · refine ⟨bs, b1.cons y, b2, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr l
        · exact b3 z hz
      · have := w2 y l; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem gst_sound {sg : Nat → Nat} {k : Nat} {ps a0 : List Nat} {row W tx : Nat → Nat} {q J : Nat}
    {n d need : Nat} {ts : List Nat} {leaf : List Nat → Bool} {skip : Nat → List Nat → Bool}
    {Q : List Nat → Prop} (perm : ∀ {l l'}, l.Perm l' → Q l → Q l') (tri : ∀ {l}, Q l → Tri sg l) {late : Nat → Prop}
    (hm : ps.length < 63) (nd : ∀ i (_ : i < ps.length), sg ps[i] &&& twOf sg (ps[i]::a0) ≠ 0)
    (h2 : ∀ w (_ : w < ps.length), (∃ z, row w = 2^64 * z) ∧ ∀ i (_ : i < ps.length) b (_ : b < ps.length),
      sg ps[b] &&& (sg ps[i] &&& sg ps[w]) = 0 → (row w).testBit (64+64*i+b) = true)
    (hJ : ∀ t i (_ : i < ps.length), J.testBit (64+64*t+i) = true → (sg ps[i]).testBit t = true)
    (hO : ∀ i (_ : i < ps.length) t, (W i).testBit (64*t) = true → (sg ps[i]).testBit t = true)
    (size : ∀ x ∈ ps, bits k x = 6) (lsize : ∀ x, late x → bits k x + 1 ≤ 6)
    (hleaf : ∀ js : List Nat, (∀ j ∈ js, j < ps.length) → wt k (js.map (fun i => ps.getD i 0) ++ a0) = need + d → leaf js = true → Q (js.map (fun i => ps.getD i 0) ++ a0) → False)
    (hskip : ∀ L (js : List Nat), (∀ j ∈ js, j < ps.length) → L ≤ d → wt k (js.map (fun i => ps.getD i 0) ++ a0) + 6*L = need + d → skip L js = true →
      ∀ t, t.length = L → Q ((js.map (fun i => ps.getD i 0) ++ a0) ++ t) → (∀ x ∈ t, late x) →
        need ≤ wt k (js.map (fun i => ps.getD i 0) ++ a0) + wt k t → False) :
    ∀ L S D O (js : List Nat), (∀ j ∈ js, j < ps.length) → S < 2^ps.length →
      (∀ i (_ : i < ps.length) b (_ : b < ps.length), sg ps[b] &&& twOf sg (ps[i]::a0) = 0 →
        (∀ j (_ : j < ps.length), j ∈ js → sg ps[b] &&& (sg ps[i] &&& sg ps[j]) = 0) → D.testBit (64+64*i+b) = true) →
      (∀ t, O.testBit (64+64*t) = true → ∃ x ∈ js.map (fun i => ps.getD i 0) ++ a0, (sg x).testBit t = true) →
      wt k (js.map (fun i => ps.getD i 0) ++ a0) + 6*L = need + d →
      gst ps.length q J tx row W n d ts leaf skip L S D O js = true →
      ∀ t, t.length = L → Q ((js.map (fun i => ps.getD i 0) ++ a0) ++ t) →
        (∀ x ∈ t, (∃ i, ∃ h : i < ps.length, ps[i] = x ∧ S.testBit i = true) ∨ late x) →
        need ≤ wt k (js.map (fun i => ps.getD i 0) ++ a0) + wt k t → False := by
  intro L
  induction L with
  | zero =>
    intro S D O js hjs _ _ _ w h t len hQ _ _
    have : t = [] := List.eq_nil_of_length_eq_zero len
    subst t
    exact hleaf js hjs (by simpa using w) h (by simpa using hQ)
  | succ L ih =>
    intro S D O js hjs hS hD hO' w h t len hQ loc hw
    let pre := js.map (fun i => ps.getD i 0) ++ a0
    have get : ∀ i (h : i < ps.length), ps.getD i 0 = ps[i] := fun i h => by simp [List.getD_eq_getElem?_getD, h]
    -- two remaining rows are compatible with each other and with everything chosen
    have pair : ∀ x y z, t.Perm (x::y::z) → sg y &&& twOf sg (x::a0) = 0 ∧ ∀ j (_ : j < ps.length), j ∈ js → sg y &&& (sg x &&& sg ps[j]) = 0 := by
      intro x y z p
      have q1 : Q ((js.map (fun i => ps.getD i 0) ++ ((x::a0) ++ [y])) ++ z) := by
        refine perm ?_ hQ
        refine (List.Perm.append_left _ p).trans ?_
        rw [List.perm_iff_count]; intro c
        simp only [List.count_append, List.count_cons, List.count_nil]; omega
      constructor
      · have t2 : Tri sg ((x::a0) ++ [y]) := fun p q r s => tri q1 p q r
          (s.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)))
        exact disjoint_two sg t2 (by simp)
      · intro j hj mj
        have s : [ps[j], x, y].Sublist ((js.map (fun i => ps.getD i 0) ++ ((x::a0) ++ [y])) ++ z) := by
          have m1 : [ps[j]].Sublist (js.map fun i => ps.getD i 0) := List.singleton_sublist.mpr (List.mem_map.mpr ⟨j, mj, get j hj⟩)
          have m2 : [x, y].Sublist ((x::a0) ++ [y]) := (List.sublist_append_right a0 [y]).cons_cons x
          exact (m1.append m2).trans (List.sublist_append_left _ _)
        have := tri q1 _ _ _ s
        rw [Nat.and_comm, Nat.and_comm (sg x)]; exact this
    obtain ⟨bs, b1, b2, b3, b4⟩ := places' (ps := ps) (S := S) (late := late) (bits k)
      (fun b h => by rw [size _ (List.getElem_mem h)]) lsize t loc
    have b4 : wt k t + t.length ≤ 6*t.length + bs.length := b4
    have two : ∀ b c, [b,c].Sublist bs → ∃ z, t.Perm (ps.getD b 0 :: ps.getD c 0 :: z) := by
      intro b c s
      obtain ⟨z, hz⟩ := ((s.map fun b => ps.getD b 0).trans b1).exists_perm_append
      exact ⟨z, by simpa using hz⟩
    have bnd : bs.Nodup := by
      rw [List.nodup_iff_sublist]; intro b s
      obtain ⟨z, hz⟩ := two b b s
      have hb := (b2 b (s.subset (by simp))).1
      have := (pair _ _ _ hz).1
      rw [get b hb] at this; exact nd b hb this
    have cmp : ∀ b ∈ bs, ∀ c ∈ bs, b ≠ c → D.testBit (64+64*b+c) = true := by
      intro b hb c hc ne
      have pr : ∃ z, t.Perm (ps.getD b 0 :: ps.getD c 0 :: z) := by
        obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hb
        rcases List.mem_append.mp hc with hc | hc
        · have s : [c, b].Sublist (u ++ b :: v) := (List.singleton_sublist.mpr hc).append ((List.nil_sublist v).cons_cons b)
          obtain ⟨z, hz⟩ := two c b s
          exact ⟨z, hz.trans (List.Perm.swap _ _ _)⟩
        · rcases List.mem_cons.mp hc with e | hc
          · exact (ne e.symm).elim
          · exact two b c ((List.singleton_sublist.mpr hc).cons_cons b |>.trans (List.sublist_append_right _ _))
      obtain ⟨z, hz⟩ := pr
      have hb' := (b2 b hb).1; have hc' := (b2 c hc).1
      have p := pair _ _ _ hz
      rw [get b hb', get c hc'] at p
      exact hD b hb' c hc' p.1 p.2
    have cnt : L + 1 ≤ bs.length + d := by omega
    -- every chosen place survives the filter
    have viable : ∀ A : Nat, A = zn (Nat.sub L d) S (enough2 ps.length S D (Nat.sub L d)) → ∀ b ∈ bs, A.testBit b = true := by
      rintro A rfl b hb
      rw [zn_eq]; split
      · exact (b2 b hb).2
      · refine enough2_bit hm hS (b2 b hb).1 (b2 b hb).2 (bs.erase b) (bnd.erase b) ?_ ?_
        · intro c hc
          have mc := (List.Nodup.mem_erase_iff bnd).mp hc
          exact ⟨(b2 c mc.2).1, (b2 c mc.2).2, cmp b hb c mc.2 (Ne.symm mc.1)⟩
        · rw [List.length_erase_of_mem hb]; show L - d ≤ _; omega
    -- the child that holds the first chosen place tried
    have child : ∀ (A i S0 : Nat), i ∈ bs → S0 < 2^ps.length → (∀ b ∈ bs, b ≠ i → A.testBit b = true → S0.testBit b = true) → (∀ b ∈ bs, A.testBit b = true) →
        (atl (Nat.sub L d) (S0 &&& (D >>> (64+64*i))) = true → gst ps.length q J tx row W n d ts leaf skip L (S0 &&& (D >>> (64+64*i))) (kd row D i) (tag64 ((O >>> 64) ||| W i)) (i::js) = true) → False := by
      intro A i S0 mi lS0 keep via go
      have go := go (by
        have p64 : 2^ps.length ≤ 2^64 := Nat.pow_le_pow_right (by omega) (by omega)
        refine atl_le (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt Nat.and_le_left lS0) p64) (bs.erase i) (bnd.erase i) ?_ ?_
        · intro b hb
          have mb := (List.Nodup.mem_erase_iff bnd).mp hb
          have := (b2 b mb.2).1
          refine ⟨by omega, ?_⟩
          rw [Nat.testBit_and, Nat.testBit_shiftRight, keep b mb.2 mb.1 (via b mb.2), cmp i mi b mb.2 (Ne.symm mb.1)]; rfl
        · rw [List.length_erase_of_mem mi]; show L - d ≤ _; omega)
      have hi := (b2 i mi).1
      have mx : ps[i] ∈ t := b1.subset (List.mem_map.mpr ⟨i, mi, get i hi⟩)
      obtain ⟨z, hz⟩ : ∃ z, t.Perm (ps[i]::z) := by
        obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp mx
        exact ⟨u ++ v, List.perm_middle⟩
      have ec : (i::js).map (fun i => ps.getD i 0) ++ a0 = ps[i] :: (js.map (fun i => ps.getD i 0) ++ a0) := by
        rw [List.map_cons, get i hi]; rfl
      have hQ' : Q (((i::js).map (fun i => ps.getD i 0) ++ a0) ++ z) := by
        refine perm ?_ hQ
        rw [ec]
        exact (List.Perm.append_left _ hz).trans List.perm_middle
      have sz := size ps[i] (List.getElem_mem hi)
      have wx : wt k ((i::js).map (fun i => ps.getD i 0) ++ a0) = bits k ps[i] + wt k (js.map (fun i => ps.getD i 0) ++ a0) := by rw [ec]; simp [wt]
      have wt' : wt k t = bits k ps[i] + wt k z := by
        show (t.map (bits k)).sum = _
        rw [(hz.map (bits k)).sum_eq]; simp [wt]
      have hjs' : ∀ j ∈ i::js, j < ps.length := by
        intro j hj; rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact hjs j hj
      have lenR : z.length = L := by have := hz.length_eq; simp at this; omega
      refine ih _ _ _ (i::js) hjs' (Nat.lt_of_le_of_lt Nat.and_le_left lS0) ?_ ?_ ?_ go z lenR hQ' ?_ (by omega)
      · intro i' hi' b hb' pre cmp
        obtain ⟨⟨z, hz⟩, r⟩ := h2 i hi
        have o := hD i' hi' b hb' pre fun j hj hm => cmp j hj (by simp [hm])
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
      · intro c hc
        rw [tag64_bit, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at hc
        rw [ec]
        rcases hc with hc | hc
        · obtain ⟨x, hx, e⟩ := hO' c hc
          exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
        · exact ⟨_, List.mem_cons_self, hO i hi c hc⟩
      · rw [wx]; rw [Nat.mul_succ] at w; omega
      · intro y hy
        rcases b3 y (hz.mem_iff.mpr (List.mem_cons_of_mem _ hy)) with ⟨b, mb, ey⟩ | l
        · have hb := (b2 b mb).1
          rw [get b hb] at ey
          have ne : b ≠ i := by
            rintro rfl
            obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hy
            have := (pair ps[b] y (u ++ v) (hz.trans (List.Perm.cons _ List.perm_middle))).1
            rw [← ey] at this; exact nd b hb this
          refine Or.inl ⟨b, hb, ey, ?_⟩
          rw [Nat.testBit_and, Nat.testBit_shiftRight, keep b mb ne (via b mb), cmp i mi b mb (Ne.symm ne)]; rfl
        · exact Or.inr l
    have h : fb (zn (Nat.sub L d) S (enough2 ps.length S D (Nat.sub L d))) (gsN q J tx row W n d ts skip (gst ps.length q J tx row W n d ts leaf skip L) L D O js) = true := h
    rw [fb_eq] at h
    have via := viable _ rfl
    have lA : zn (Nat.sub L d) S (enough2 ps.length S D (Nat.sub L d)) < 2^ps.length := by
      rw [zn_eq]; split
      · exact hS
      · exact enough2_lt hS
    generalize zn (Nat.sub L d) S (enough2 ps.length S D (Nat.sub L d)) = A at h via lA
    have h : cond (Nat.ble (Nat.succ L) d) (cond (lq row W (gst ps.length q J tx row W n d ts leaf skip L) (Nat.sub L d) D O js n A A) (skip (Nat.succ L) js) false)
      (gl q J O tx (gsB row W n (gst ps.length q J tx row W n d ts leaf skip L) (Nat.sub L d) D O js A) (Nat.mul (Nat.shiftRight O 64) 255) 60 ts (Nat.sub L d) A) = true := h
    cases le : Nat.ble (Nat.succ L) d with
    | true =>
      rw [le, Bool.cond_true] at h
      obtain ⟨h1, h2⟩ := cond_and h
      have le := Nat.le_of_ble_eq_true le
      by_cases e : bs = []
      · subst e
        exact hskip (L+1) js hjs le w h2 t len hQ (fun x hx => (b3 x hx).resolve_left (by simp)) hw
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ e
        obtain ⟨i, mi, S0, g1, g0, g2⟩ := lq_sound (bs := bs) _ _ _ _ _ _ _ _ _ _ lA h1 ⟨b, hb, via b hb⟩
        exact child A i S0 mi g0 g2 via g1
    | false =>
      rw [le, Bool.cond_false] at h
      have lt : d < L + 1 := by
        apply Nat.lt_of_not_le; intro c
        rw [show Nat.ble (Nat.succ L) d = true from Nat.ble_eq_true_of_le c] at le; simp at le
      have sub3 : ∀ x y z : Nat, [x,y,z].Sublist t → ∃ r, t.Perm (x::y::z::r) := by
        intro x y z s
        obtain ⟨r, hr⟩ := s.exists_perm_append
        exact ⟨r, by simpa using hr⟩
      have cap2 : ∀ c, (bs.filter fun b => J.testBit (64+64*c+b)).length ≤ 2 := by
        intro c
        apply Nat.le_of_not_lt; intro gt
        have s := List.filter_sublist (p := fun b => J.testBit (64+64*c+b)) (l := bs)
        have al : ∀ b ∈ bs.filter fun b => J.testBit (64+64*c+b), (sg (ps.getD b 0)).testBit c = true := by
          intro b hb
          obtain ⟨m1, m2⟩ := List.mem_filter.mp hb
          have hb := (b2 b m1).1
          rw [get b hb]; exact hJ c b hb m2
        revert gt s al
        generalize (bs.filter fun b => J.testBit (64+64*c+b)) = F
        intro gt s al
        match F, gt, s, al with
        | x::y::z::F, _, s, al =>
          have s3 : [x,y,z].Sublist bs := List.Sublist.trans (by simp) s
          have := tri hQ _ _ _ (((s3.map fun b => ps.getD b 0).trans b1).trans (List.sublist_append_right _ _))
          have t := congrArg (fun v => Nat.testBit v c) this
          simp only [Nat.testBit_and, Nat.zero_testBit, al x (by simp), al y (by simp), al z (by simp)] at t
          simp at t
      have cap1 : ∀ c, O.testBit (64+64*c) = true → (bs.filter fun b => J.testBit (64+64*c+b)).length ≤ 1 := by
        intro c oc
        apply Nat.le_of_not_lt; intro gt
        obtain ⟨w0, mw, hw0⟩ := hO' c oc
        have s := List.filter_sublist (p := fun b => J.testBit (64+64*c+b)) (l := bs)
        have al : ∀ b ∈ bs.filter fun b => J.testBit (64+64*c+b), (sg (ps.getD b 0)).testBit c = true := by
          intro b hb
          obtain ⟨m1, m2⟩ := List.mem_filter.mp hb
          have hb := (b2 b m1).1
          rw [get b hb]; exact hJ c b hb m2
        revert gt s al
        generalize (bs.filter fun b => J.testBit (64+64*c+b)) = F
        intro gt s al
        match F, gt, s, al with
        | x::y::F, _, s, al =>
          have s3 : [x,y].Sublist bs := List.Sublist.trans (by simp) s
          have := tri hQ _ _ _ ((List.singleton_sublist.mpr mw).append ((s3.map fun b => ps.getD b 0).trans b1))
          have t := congrArg (fun v => Nat.testBit v c) this
          simp only [Nat.testBit_and, Nat.zero_testBit, hw0, al x (by simp), al y (by simp)] at t
          simp at t
      obtain ⟨B, hB, ex⟩ := gl_sound q J O tx _ (bs := bs) (fun b hb => by have := (b2 b hb).1; omega) cap2 cap1 _ _ _ _ h (by
        rw [List.filter_eq_self.mpr via]; show L - d < _; omega)
      obtain ⟨i, mi, S0, g1, g0, g2⟩ := lq_sound (bs := bs) _ _ _ _ _ _ _ _ _ _ lA hB ex
      exact child A i S0 mi g0 g2 via g1

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
