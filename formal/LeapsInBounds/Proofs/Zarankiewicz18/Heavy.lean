import LeapsInBounds.Proofs.Zarankiewicz18.Swap

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-!
Rows of size at least 7. The matrix is taken with its list of row keys minimal over all
orders of rows and columns. A prefix is rejected when a stored relabelling makes it
smaller. `Tr` is the stored search tree. Every surviving prefix must appear in a table.
-/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

/-! ### the stored tree -/

/-- Positions where columns `j` and `j+1` agree, or have a 0 before a 1. -/
def tie (k x : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub k 1)) 1)
  (Nat.mod (Nat.xor x (Nat.shiftRight x 1)) (Nat.pow 2 (Nat.sub k 1)))
def bad (k x : Nat) : Nat := Nat.land (Nat.shiftRight x 1) (Nat.sub (Nat.sub (Nat.pow 2 k) 1) x)

def tieOf (k : Nat) : List Nat → Nat
  | [] => 2^(k-1) - 1
  | x::a => tieOf k a &&& tie k x

theorem tie_bit {k x j : Nat} (h : (tie k x).testBit j = true) : x.testBit j = x.testBit (j+1) := by
  have e : tie k x = 2^(k-1) - ((x ^^^ (x >>> 1)) % 2^(k-1) + 1) := by
    show 2^(k-1) - 1 - _ = _; rw [Nat.sub_sub, Nat.add_comm]; rfl
  rw [e, Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (Nat.pow_pos (by omega)))] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.testBit_mod_two_pow, Nat.testBit_xor,
    Nat.testBit_shiftRight, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  rcases h with ⟨lt, h | h⟩
  · omega
  · rw [Nat.add_comm 1 j] at h
    revert h; cases x.testBit j <;> cases x.testBit (j+1) <;> simp

theorem tieOf_bit {k j : Nat} (a : List Nat) (h : (tieOf k a).testBit j = true) :
    j < k - 1 ∧ ∀ x ∈ a, x.testBit j = x.testBit (j+1) := by
  induction a with
  | nil => rw [tieOf, Nat.testBit_two_pow_sub_one] at h; exact ⟨by simpa using h, by simp⟩
  | cons x a ih =>
    rw [tieOf, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨l, g⟩ := ih h.1
    refine ⟨l, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact tie_bit h.2
    · exact g y hy

theorem cols_next {j : Nat} {a t : List Nat} {x : Nat} (h : ∀ y ∈ a, y.testBit j = y.testBit (j+1))
    (c : cols j (a ++ x::t) = true) : x.testBit j = true ∨ x.testBit (j+1) = false := by
  induction a with
  | nil =>
    rw [List.nil_append, cols] at c
    split at c
    · rename_i e; have := eq_of_beq e; rw [this]; cases x.testBit (j+1) <;> simp
    · exact Or.inl c
  | cons y a ih =>
    rw [List.cons_append, cols, h y (by simp)] at c
    simp only [beq_self_eq_true, ite_true] at c
    exact ih (fun z hz => h z (by simp [hz])) c

theorem bad_free {k : Nat} {a t : List Nat} {x : Nat} (hx : x < 2^k)
    (c : ∀ j, j + 1 < k → cols j (a.reverse ++ x::t) = true) : bad k x &&& tieOf k a = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.zero_testBit, Nat.testBit_and]
  cases e : (tieOf k a).testBit j with
  | false => simp
  | true =>
    obtain ⟨l, g⟩ := tieOf_bit a e
    have := cols_next (fun y hy => g y (List.mem_reverse.mp hy)) (c j (by omega))
    have b : (bad k x).testBit j = (x.testBit (j+1) && (decide (j < k) && !x.testBit j)) := by
      show ((x >>> 1) &&& (2^k - 1 - x)).testBit j = _
      rw [Nat.sub_sub, Nat.add_comm 1 x, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_succ hx, Nat.add_comm 1 j]
    rw [b]; rcases this with h | h <;> simp [h]

/-- Nodes name the candidate by its field number. -/
inductive Tr where
  | stop
  | cut (i : Nat)
  | wit (i : Nat) (s : Sw) (rho : List Nat) (next : Tr)
  | node (i f : Nat) (child next : Tr)

/-- Guard bit of field `i`. -/
noncomputable def pos (B i : Nat) : Nat := Nat.sub (Nat.mul B (Nat.succ i)) 1

theorem pos_eq (q i : Nat) : pos (q+1) (i+1) = (q+1)*(i+1)+q := by
  show (q+1)*(i+1+1) - 1 = _; rw [Nat.mul_succ (q+1) (i+1)]; omega

section
variable (k w q B W F cnt P R H X : Nat)

/-- State: candidates, rows left, weight left, ties, once, twice, code of the prefix, its keys. -/
noncomputable def hv : Tr → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun S _ _ _ _ _ _ _ => Nat.blt S (Nat.pow 2 B))
    (fun i S L need _ _ _ _ _ => cond (Nat.blt S (Nat.pow 2 (Nat.mul B (Nat.succ i))))
      (force (bits k (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k))) fun c =>
        cond (Nat.blt 0 c) (Nat.blt (Nat.mul L c) need) false) false)
    (fun i s rho _ ih S L need ti on tw code kc => isZero i false
      (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x => force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k x)) fun kc' =>
        cond (lower k w (ones w (Nat.sub 18 L)) (Nat.sub 18 L) kc' s rho)
          (force (Nat.xor S (Nat.pow 2 (pos B i))) fun S => ih S L need ti on tw code kc) false))
    (fun i f _ _ ihc ihn S L need ti on tw code kc => isZero i false
      (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        force (pos B i) fun b => force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q)) fun g =>
        force (Nat.sub L 1) fun L' => force (Nat.sub need (bits k x)) fun need' =>
        force (Nat.add (Nat.mul code (Nat.pow 2 k)) x) fun code' => force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k x)) fun kc' =>
        force (Nat.lor tw (Nat.land on g)) fun tw' => force (Nat.lor on g) fun on' =>
        force (Nat.land ti (tie k x)) fun ti' =>
        cond (cond (Nat.ble need' (Nat.mul 6 L')) (cond (Nat.blt f cnt) (Nat.beq (fld W F f) code') false) true)
          (cond (force (next P R H (Nat.add tw' (Nat.mul (Nat.pow 2 q) ti')) (Nat.succ b)) fun S => ihc S L' need' ti' on' tw' code' kc')
            (force (Nat.xor S (Nat.pow 2 b)) fun S => ihn S L need ti on tw code kc) false) false))

theorem hv_wit (i : Nat) (s : Sw) (rho : List Nat) (n : Tr) (S L need ti on tw code kc : Nat) :
    hv k w q B W F cnt P R H X (.wit i s rho n) S L need ti on tw code kc =
      if i = 0 then false else
        cond (lower k w (ones w (18 - L)) (18 - L) (kc * 2^w + key k (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k))) s rho)
          (hv k w q B W F cnt P R H X n (S ^^^ 2^pos B i) L need ti on tw code kc) false := by
  have e : hv k w q B W F cnt P R H X (.wit i s rho n) S L need ti on tw code kc =
    isZero i false
      (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x => force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k x)) fun kc' =>
        cond (lower k w (ones w (Nat.sub 18 L)) (Nat.sub 18 L) kc' s rho)
          (force (Nat.xor S (Nat.pow 2 (pos B i))) fun S => hv k w q B W F cnt P R H X n S L need ti on tw code kc) false) := rfl
  rw [e]; simp only [force_eq, isZero_eq]; rfl

theorem hv_node (i f : Nat) (c n : Tr) (S L need ti on tw code kc : Nat) (x g : Nat)
    (hx : Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k) = x)
    (hg : Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q) = g)
    (h : hv k w q B W F cnt P R H X (.node i f c n) S L need ti on tw code kc = true) : i ≠ 0 ∧
    (need - bits k x ≤ 6*(L-1) → f < cnt ∧ fld W F f = code * 2^k + x) ∧
    hv k w q B W F cnt P R H X c (next P R H ((tw ||| (on &&& g)) + 2^q * (ti &&& tie k x)) (pos B i + 1)) (L-1)
      (need - bits k x) (ti &&& tie k x) (on ||| g) (tw ||| (on &&& g)) (code * 2^k + x) (kc * 2^w + key k x) = true ∧
    hv k w q B W F cnt P R H X n (S ^^^ 2^pos B i) L need ti on tw code kc = true := by
  have e : hv k w q B W F cnt P R H X (.node i f c n) S L need ti on tw code kc = isZero i false
      (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        force (pos B i) fun b => force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q)) fun g =>
        force (Nat.sub L 1) fun L' => force (Nat.sub need (bits k x)) fun need' =>
        force (Nat.add (Nat.mul code (Nat.pow 2 k)) x) fun code' => force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k x)) fun kc' =>
        force (Nat.lor tw (Nat.land on g)) fun tw' => force (Nat.lor on g) fun on' =>
        force (Nat.land ti (tie k x)) fun ti' =>
        cond (cond (Nat.ble need' (Nat.mul 6 L')) (cond (Nat.blt f cnt) (Nat.beq (fld W F f) code') false) true)
          (cond (force (next P R H (Nat.add tw' (Nat.mul (Nat.pow 2 q) ti')) (Nat.succ b)) fun S =>
              hv k w q B W F cnt P R H X c S L' need' ti' on' tw' code' kc')
            (force (Nat.xor S (Nat.pow 2 b)) fun S => hv k w q B W F cnt P R H X n S L need ti on tw code kc) false) false) := rfl
  rw [e] at h; simp only [force_eq, isZero_eq] at h
  split at h
  · simp at h
  rename_i nz
  rw [hx, hg] at h
  obtain ⟨h1, h⟩ := cond_and h
  obtain ⟨h2, h3⟩ := cond_and h
  refine ⟨nz, ?_, h2, h3⟩
  intro le
  rw [show Nat.ble (Nat.sub need (bits k x)) (Nat.mul 6 (Nat.sub L 1)) = true from Nat.ble_eq_true_of_le le, Bool.cond_true] at h1
  obtain ⟨h4, h5⟩ := cond_and h1
  exact ⟨Nat.le_of_ble_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
end

/-- Field of a heavy row: signature, then the tie positions it may not use. -/
noncomputable def hsig (sg : Nat → Nat) (q k x : Nat) : Nat := sg x + 2^q * bad k x

theorem wt_le (k : Nat) (t : List Nat) (c : Nat) (h : ∀ x ∈ t, bits k x ≤ c) : wt k t ≤ t.length * c := by
  induction t with
  | nil => simp [wt]
  | cons x t ih =>
    have a := ih (fun y hy => h y (by simp [hy]))
    have b := h x (by simp)
    simp only [wt, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at a ⊢; omega

theorem top_bit {S q i : Nat} (m : Nat) (hb : S.testBit ((q+1)*(i+1)+q) = true) :
    (S ^^^ 2^pos (q+1) (m+1)).testBit ((q+1)*(i+1)+q) = true ∨ i = m := by
  rw [pos_eq]
  by_cases e : i = m
  · exact Or.inr e
  · left
    rw [Nat.testBit_xor, hb, Nat.testBit_two_pow_of_ne]; rfl
    intro h; have := congrArg (· / (q+1)) h
    simp only [div_field] at this; omega

theorem hv_sound {sg : Nat → Nat} {w q m W F cnt P R H X : Nat} {hs : List Nat} {M : Square} {rs cs : List I}
    (hq : 60 ≤ q) (hk : 1 ≤ cs.length) (lr : rs.length = 17) (hw : (cs.length+1) * 2^cs.length ≤ 2^w) (can : Canon M rs cs) (nd : rs.Nodup)
    (hm : q + cs.length - 1 = m)
    (hp : Holds (hsig sg q cs.length) m cs.length hs P R H X)
    (ord : hs.Pairwise fun x y => key cs.length y < key cs.length x)
    (cov : ∀ x, x < 2^cs.length → 7 ≤ bits cs.length x → x ∈ hs)
    (fit : ∀ x ∈ encode M rs cs, x < 2^cs.length ∧ sg x < 2^q)
    (sgfit : ∀ x ∈ hs, sg x < 2^q)
    (tri : Tri sg (encode M rs cs)) (trir : ∀ l, l.Perm (encode M rs cs) → Tri sg l)
    (sorted : (encode M rs cs).Pairwise fun x y => key cs.length x ≤ key cs.length y)
    (col : ∀ j, j + 1 < cs.length → cols j (encode M rs cs) = true) :
    ∀ tr S L need a, hv cs.length w q (m+1) W F cnt P R H X tr S L need (tieOf cs.length a) (onOf sg a) (twOf sg a)
        (codeOf cs.length a) (codeOf w (a.map (key cs.length))) = true →
      ∀ x t, encode M rs cs = a.reverse ++ x::t → (x::t).length = L → need ≤ wt cs.length (x::t) →
      (∃ i, Loc m hs S x i) →
      ∃ f a' t', f < cnt ∧ fld W F f = codeOf cs.length a' ∧ encode M rs cs = a'.reverse ++ t' ∧
        ∀ y ∈ t', bits cs.length y ≤ 6 := by
  have kw : cs.length ≤ w := by
    have h := hw; rw [Nat.add_mul, Nat.one_mul] at h
    exact (Nat.pow_le_pow_iff_right (by omega)).mp (by omega : 2^cs.length ≤ 2^w)
  have kfit : ∀ x, x < 2^cs.length → key cs.length x < 2^w := by
    intro x hx
    refine Nat.lt_of_lt_of_le ?_ hw
    show (cs.length - bits cs.length x) * 2^cs.length + x < _
    have := Nat.mul_le_mul_right (2^cs.length) (Nat.sub_le cs.length (bits cs.length x))
    rw [Nat.add_mul, Nat.one_mul]; omega
  have el : (encode M rs cs).length = 17 := by simp [encode, lr]
  intro tr
  induction tr with
  | stop =>
    intro S L need a h x t _ _ _ ⟨i, hi, _, hb⟩
    have := small_bit h hb
    rw [div_field] at this; omega
  | cut c =>
    intro S L need a h x t e len hw ⟨i, hi, ex, hb⟩
    have h : cond (Nat.blt S (Nat.pow 2 (Nat.mul (m+1) (Nat.succ c))))
      (force (bits cs.length (Nat.mod (Nat.shiftRight X (Nat.mul cs.length c)) (Nat.pow 2 cs.length))) fun c =>
        cond (Nat.blt 0 c) (Nat.blt (Nat.mul L c) need) false) false = true := h
    obtain ⟨hS, h⟩ := cond_and h
    rw [force_eq] at h
    have hS : S < 2^((m+1)*(c+1)) := Nat.le_of_ble_eq_true hS
    have d : (m+1)*(i+1)+m < (m+1)*(c+1) :=
      (Nat.pow_lt_pow_iff_right (by omega)).mp (Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hb) hS)
    have d := Nat.div_lt_of_lt_mul d
    rw [div_field] at d
    obtain ⟨n, rfl⟩ : ∃ n, c = n+1 := ⟨c-1, by omega⟩
    obtain ⟨h0, h⟩ := cond_and h
    have h0 : 0 < bits cs.length (Nat.mod (Nat.shiftRight X (Nat.mul cs.length (n+1))) (Nat.pow 2 cs.length)) :=
      Nat.le_of_ble_eq_true h0
    have h : L * bits cs.length (Nat.mod (Nat.shiftRight X (Nat.mul cs.length (n+1))) (Nat.pow 2 cs.length)) + 1 ≤ need :=
      Nat.le_of_ble_eq_true h
    by_cases lt : n < hs.length
    · rw [hp.cell lt] at h
      have kx : key cs.length hs[n] ≤ key cs.length x := by
        rw [← ex]
        by_cases q : i = n
        · subst q; exact Nat.le_refl _
        · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp ord i n hi lt (by omega))
      have bx := Quad.key_le_bits (fit x (by rw [e]; simp)).1 kx
      have all : ∀ y ∈ x::t, bits cs.length y ≤ bits cs.length hs[n] := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact bx
        · have s := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sorted)).2.1).1 y hy
          exact Nat.le_trans (Quad.key_le_bits (fit y (by rw [e]; simp [hy])).1 s) bx
      have := wt_le cs.length (x::t) _ all
      rw [len] at this; omega
    · -- the top field lies above the pool, so it reads zero
      have z : Nat.mod (Nat.shiftRight X (Nat.mul cs.length (n+1))) (Nat.pow 2 cs.length) = 0 := by
        have pl : ∀ l : List Nat, (∀ x ∈ l, x < 2^cs.length) → pack cs.length l < 2^(cs.length * l.length) := by
          intro l
          induction l with
          | nil => intro _; simp [pack]
          | cons y l ih =>
            intro h
            have a := ih fun z hz => h z (by simp [hz])
            have b := h y (by simp)
            have := Nat.mul_le_mul_left (2^cs.length) a
            rw [Nat.succ_eq_add_one, Nat.mul_succ] at this
            rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(cs.length * l.length))]; omega
        rw [hp.x]
        have f := fld_shift cs.length (pack cs.length hs) n
        refine f.trans ?_
        show (pack cs.length hs >>> (cs.length * n)) % 2^cs.length = 0
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (pl hs hp.fit)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))), Nat.zero_mod]
      have bz : ∀ k, bits k 0 = 0 := by intro k; induction k with
        | zero => rfl
        | succ k ih => simp [bits, ih]
      rw [z, bz] at h0; omega
  | wit c s rho n ih =>
    intro S L need a h x t e len hw ⟨i, hi, ex, hb⟩
    rw [hv_wit] at h
    split at h
    · simp at h
    · rename_i nz
      obtain ⟨n', rfl⟩ : ∃ n, c = n+1 := ⟨c - 1, by omega⟩
      obtain ⟨h1, h2⟩ := cond_and h
      rcases top_bit n' hb with b | eq
      · exact ih _ L need a h2 x t e len hw ⟨i, hi, ex, b⟩
      · subst eq
        rw [hp.cell hi, ex] at h1
        exact (not_lower can nd (a := x::a) (t := t) kw (fun y hy => kfit y (fit y (by rw [e]; simp at hy ⊢; rcases hy with h | h <;> simp [h])).1)
          (by rw [e]; simp) (by rw [show (x::a).length = 18 - L by rw [e] at el; simp at el len ⊢; omega]; exact h1)).elim
  | node v f c n ihc ihn =>
    intro S L need a h x t e len hw ⟨i, hi, ex, hb⟩
    have nz := (hv_node _ _ _ _ _ _ _ _ _ _ _ v f c n S L need _ _ _ _ _ _ _ rfl rfl h).1
    obtain ⟨n', rfl⟩ : ∃ n, v = n+1 := ⟨v - 1, by omega⟩
    have top := top_bit n' hb
    by_cases eq : i = n'
    · subst eq
      have fx := fit x (by rw [e]; simp)
      have hg : Nat.mod (Nat.shiftRight P (Nat.mul (m+1) (i+1))) (Nat.pow 2 q) = sg x := by
        have f := hp.field hi
        have dv : (2:Nat)^q ∣ 2^(m+1) := Nat.pow_dvd_pow 2 (by omega)
        have : Nat.mod (Nat.mod (Nat.shiftRight P (Nat.mul (m+1) (i+1))) (2^(m+1))) (2^q) =
            Nat.mod (Nat.shiftRight P (Nat.mul (m+1) (i+1))) (2^q) := Nat.mod_mod_of_dvd _ dv
        refine this.symm.trans ?_
        rw [f, ex]; show (sg x + 2^q * bad cs.length x) % 2^q = sg x
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fx.2]
      obtain ⟨_, h1, h2, _⟩ := hv_node _ _ _ _ _ _ _ _ _ _ _ _ f c n S L need _ _ _ _ _ x (sg x) (by rw [hp.cell hi, ex]) hg h
      have wx : wt cs.length (x::t) = bits cs.length x + wt cs.length t := by simp [wt]
      have e' : encode M rs cs = (x::a).reverse ++ t := by rw [e]; simp
      have st := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sorted)).2.1)
      by_cases small : ∀ y ∈ t, bits cs.length y ≤ 6
      · have b := wt_le cs.length t 6 small
        have l : t.length = L - 1 := by simp at len; omega
        obtain ⟨fl, fe⟩ := h1 (by rw [l] at b; omega)
        exact ⟨f, x::a, t, fl, fe, e', small⟩
      · cases t with
        | nil => simp at small
        | cons y t =>
          have y7 : 7 ≤ bits cs.length y := by
            apply Nat.le_of_not_lt; intro lt
            apply small; intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · omega
            · have s := (List.pairwise_cons.mp st.2).1 z hz
              have := Quad.key_le_bits (fit z (by rw [e]; simp [hz])).1 s; omega
          have fy := fit y (by rw [e]; simp)
          obtain ⟨j, hj, ey⟩ := List.getElem_of_mem (cov y fy.1 y7)
          have ji : j ≤ i := by
            apply Nat.le_of_not_lt; intro lt
            have o := List.pairwise_iff_getElem.mp ord i j hi hj lt
            rw [ex, ey] at o
            have := st.1 y (by simp); omega
          refine ihc _ (L-1) _ (x::a) h2 y t e' (by simp at len ⊢; omega) (by omega) ⟨j, hj, ey, ?_⟩
          have pr : ((x::a) ++ (y::t)).Perm (encode M rs cs) := by
            rw [e']; exact List.Perm.append_right _ (List.reverse_perm _).symm
          have z1 := disjoint_two sg (trir _ pr) (y := y) (by simp)
          have z2 : bad cs.length y &&& tieOf cs.length (x::a) = 0 := bad_free fy.1 (fun j hj => e' ▸ col j hj)
          have t1 : twOf sg (x::a) < 2^q := twOf_lt sg _ fun z hz => by
            have : z ∈ encode M rs cs := by rw [e']; exact List.mem_append_left _ (List.mem_reverse.mpr hz)
            exact (fit z this).2
          have t2 : tieOf cs.length (x::a) < 2^(cs.length-1) := by
            apply Nat.lt_of_le_of_lt Nat.and_le_right
            apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            have := Nat.pow_pos (n := cs.length-1) (by omega : 0 < 2)
            show 2^(cs.length-1) - 1 < _; omega
          have T : twOf sg (x::a) + 2^q * tieOf cs.length (x::a) < 2^m := by
            have a := Nat.mul_le_mul_left (2^q) t2
            rw [Nat.succ_eq_add_one, Nat.mul_succ, ← Nat.pow_add, show q + (cs.length-1) = m by omega] at a; omega
          refine hp.sel (by omega) T hj ?_ ?_
          · rw [ey]
            show (sg y + 2^q * bad cs.length y) &&& (twOf sg (x::a) + 2^q * tieOf cs.length (x::a)) = 0
            rw [split_land fy.2 t1, z1, z2]; simp
          · rw [pos_eq]
            have q1 := Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ ji); simp only [Nat.succ_eq_add_one] at q1; omega
    · have b2 := top.resolve_right eq
      have h3 : hv cs.length w q (m+1) W F cnt P R H X n (S ^^^ 2^pos (m+1) (n'+1)) L need (tieOf cs.length a) (onOf sg a) (twOf sg a)
          (codeOf cs.length a) (codeOf w (a.map (key cs.length))) = true :=
        (hv_node _ _ _ _ _ _ _ _ _ _ _ _ f c n S L need _ _ _ _ _ _ _ rfl rfl h).2.2.2
      exact ihn _ L need a h3 x t e len hw ⟨i, hi, ex, b2⟩

end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
