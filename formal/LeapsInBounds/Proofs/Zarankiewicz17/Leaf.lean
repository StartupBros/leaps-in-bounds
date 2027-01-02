import LeapsInBounds.Proofs.Zarankiewicz17.Light

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
Excluding a complete core. Rows are listed latest first, and row `r` is the one with `r`
rows after it in the list. An outside column is a set `y` of rows.
* Four rows sharing three core columns cannot all lie in `y`.
* Four rows sharing two core columns lie in at most one outside column.
`U` is a bit mask over all 11-element row sets. It starts full, and loses sets ruled out
by the first rule (`uz`), then by chosen four-sets of the second kind (`fin`).
-/
namespace Karp
open Z17Core.Rect (bits)

/-! ### 11-element sets -/

/-- All `k`-element subsets of `n` rows, as masks. -/
def subs : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 => subs n (k+1) ++ (subs n k).map (2^n + ·)

/-- Number of sets in `subs`. -/
def nsub : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => Nat.add (nsub n (k+1)) (nsub n k)

theorem nsub_eq (n k : Nat) : (subs n k).length = nsub n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k with
    | zero => rfl
    | succ k => simp only [subs, nsub, List.length_append, List.length_map, ih]; rfl

/-- The sets in `subs n k` that contain row `r`. -/
def has : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | 0, _+1, _ => 0
  | n+1, k+1, r => Nat.add (has n (k+1) r) (Nat.mul (Nat.pow 2 (nsub n (k+1)))
      (cond (Nat.beq r n) (Nat.sub (Nat.pow 2 (nsub n k)) 1) (has n k r)))

theorem subs_lt (n k : Nat) : ∀ y ∈ subs n k, y < 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [subs]
  | succ n ih => cases k with
    | zero => intro y hy; simp [subs] at hy; subst hy; exact Nat.pow_pos (by omega)
    | succ k =>
      intro y hy
      rw [Nat.pow_succ]
      rcases List.mem_append.mp hy with h | h
      · have := ih _ y h; omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h; have := ih _ z hz; omega

theorem has_bit (n k r : Nat) : has n k r < 2^(subs n k).length ∧
    ∀ i (h : i < (subs n k).length), (has n k r).testBit i = (subs n k)[i].testBit r := by
  induction n generalizing k with
  | zero => cases k <;> simp [subs, has]
  | succ n ih => cases k with
    | zero => simp [subs, has]
    | succ k =>
      obtain ⟨a1, a2⟩ := ih (k+1)
      obtain ⟨b1, b2⟩ := ih k
      rw [nsub_eq] at a1 b1
      have c : cond (Nat.beq r n) (Nat.sub (Nat.pow 2 (nsub n k)) 1) (has n k r) < 2^(nsub n k) := by
        cases Nat.beq r n
        · exact b1
        · have := Nat.pow_pos (n := nsub n k) (by omega : 0 < 2)
          show 2^(nsub n k) - 1 < _; omega
      have e : has (n+1) (k+1) r = has n (k+1) r + 2^(nsub n (k+1)) *
        (cond (Nat.beq r n) (Nat.sub (Nat.pow 2 (nsub n k)) 1) (has n k r)) := rfl
      have l : (subs (n+1) (k+1)).length = nsub n (k+1) + nsub n k := by rw [nsub_eq]; rfl
      constructor
      · rw [l, e, Nat.pow_add]
        have := Nat.mul_le_mul_left (2^(nsub n (k+1))) c
        rw [Nat.succ_eq_add_one, Nat.mul_succ] at this; omega
      · intro i hi
        rw [l] at hi
        rw [e, split_bit a1]
        simp only [subs]
        by_cases lt : i < nsub n (k+1)
        · rw [if_pos lt, List.getElem_append_left (by rw [nsub_eq]; exact lt)]
          exact a2 i _
        · rw [if_neg lt, List.getElem_append_right (by rw [nsub_eq]; omega), List.getElem_map]
          have hj : i - nsub n (k+1) < (subs n k).length := by rw [nsub_eq]; omega
          have ys := subs_lt n k _ (List.getElem_mem hj)
          simp only [nsub_eq]
          have b := b2 _ hj
          cases q : Nat.beq r n with
          | true =>
            have q := Nat.eq_of_beq_eq_true q; subst q
            rw [Bool.cond_true]
            have : (2^(nsub r k) - 1).testBit (i - nsub r (k+1)) = true := by
              rw [Nat.testBit_two_pow_sub_one]; simp; omega
            refine this.trans ?_
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ys]; rfl
          | false =>
            rw [Bool.cond_false, b]
            have ne : r ≠ n := by intro h; subst h; simp at q
            by_cases lt : r < n
            · rw [Nat.testBit_two_pow_add_gt lt]
            · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ys (Nat.pow_le_pow_right (by omega) (by omega))),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 2^n + _ < 2^(n+1)) (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Every set with at least `k` elements contains a listed one. -/
theorem subs_cover (n : Nat) : ∀ k (y : Nat), k ≤ (((List.range n).filter fun r => y.testBit r)).length →
    ∃ z ∈ subs n k, ∀ r, z.testBit r = true → r < n ∧ y.testBit r = true := by
  induction n with
  | zero => intro k y h; simp at h; subst h; exact ⟨0, by simp [subs], by simp⟩
  | succ n ih =>
    intro k y h
    cases k with
    | zero => exact ⟨0, by simp [subs], by simp⟩
    | succ k =>
      rw [List.range_succ, List.filter_append, List.length_append] at h
      cases e : y.testBit n with
      | false =>
        simp [e] at h
        obtain ⟨z, hz, c⟩ := ih (k+1) y h
        exact ⟨z, by simp [subs, hz], fun r hr => by have := c r hr; exact ⟨by omega, this.2⟩⟩
      | true =>
        simp [e] at h
        obtain ⟨z, hz, c⟩ := ih k y h
        refine ⟨2^n + z, by simp only [subs, List.mem_append, List.mem_map]; exact Or.inr ⟨z, hz, rfl⟩, ?_⟩
        intro r hr
        have zl := subs_lt n k z hz
        rcases Nat.lt_trichotomy r n with lt | rfl | gt
        · rw [Nat.testBit_two_pow_add_gt lt] at hr; have := c r hr; exact ⟨by omega, this.2⟩
        · exact ⟨by omega, e⟩
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 2^n + z < 2^(n+1)) (Nat.pow_le_pow_right (by omega) gt))] at hr
          simp at hr

/-! ### rows containing a given set of columns -/

def unit (j T : Nat) : Nat := cond (T.testBit j) 0 1

/-- 1 if the column set `T` lies in the row `x`, else 0. -/
noncomputable def chi (k T x : Nat) : Nat := sigA ((List.range k).map fun j => unit j T) x 1

theorem chi_le (k T x : Nat) : chi k T x ≤ 1 := by
  have := sigA_lt (q := 1) ((List.range k).map fun j => unit j T) x 1 (by decide)
  unfold chi; omega

theorem chi_sub {k T x : Nat} (h : (chi k T x).testBit 0 = true) : ∀ j < k, T.testBit j = true → x.testBit j = true := by
  intro j hj ht
  have b := (sigA_bit _ _ _ _ h).2 j (by simpa using hj)
  cases e : x.testBit j with
  | true => rfl
  | false => have := b e; simp [unit, ht] at this

/-- The rows containing `T`. -/
noncomputable def rset (k T : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x a r => r + 2^a.length * chi k T x)

def rowAt (a : List Nat) (r : Nat) : Nat := a.reverse.getD r 0

theorem rowAt_cons (x : Nat) (a : List Nat) (r : Nat) (h : r < a.length) : rowAt (x::a) r = rowAt a r := by
  unfold rowAt; rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h), ← List.getD_eq_getElem?_getD]

theorem rset_lt (k T : Nat) (a : List Nat) : rset k T a < 2^a.length := by
  induction a with
  | nil => exact Nat.pow_pos (by omega)
  | cons x a ih =>
    show rset k T a + 2^a.length * chi k T x < 2^(a.length+1)
    have := Nat.mul_le_mul_left (2^a.length) (chi_le k T x)
    rw [Nat.pow_succ]; omega

theorem rset_bit (k T : Nat) (a : List Nat) (r : Nat) (h : (rset k T a).testBit r = true) :
    r < a.length ∧ ∀ j < k, T.testBit j = true → (rowAt a r).testBit j = true := by
  induction a with
  | nil => simp [rset] at h
  | cons x a ih =>
    have h : (rset k T a + 2^a.length * chi k T x).testBit r = true := h
    rw [split_bit (rset_lt k T a)] at h
    split at h
    · rename_i lt
      obtain ⟨_, b⟩ := ih h
      exact ⟨by simp; omega, by rw [rowAt_cons x a r lt]; exact b⟩
    · have z : r - a.length = 0 := by
        apply Classical.byContradiction; intro ne
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (chi_le k T x) (Nat.one_lt_two_pow ne))] at h
        simp at h
      have e : r = a.length := by omega
      subst e
      rw [Nat.sub_self] at h
      refine ⟨by simp, ?_⟩
      have : rowAt (x::a) a.length = x := by
        unfold rowAt; rw [List.reverse_cons, List.getD_eq_getElem?_getD]; simp
      rw [this]; exact chi_sub h

/-- Packed columns tables: field `t` of `sp` tells whether the `t`-th column set lies in `x`. -/
def avoid (w : Nat) (l : List Nat) (j : Nat) : Nat := pack w (l.map (unit j))

theorem pack_land {w : Nat} (l : List Nat) (f g : Nat → Nat) (hf : ∀ T ∈ l, f T < 2^w) (hg : ∀ T ∈ l, g T < 2^w) :
    pack w (l.map f) &&& pack w (l.map g) = pack w (l.map fun T => f T &&& g T) := by
  induction l with
  | nil => simp [pack]
  | cons T l ih =>
    simp only [List.map_cons, pack]
    rw [split_land (hf T (by simp)) (hg T (by simp)), ih (fun T h => hf T (by simp [h])) (fun T h => hg T (by simp [h]))]

theorem pack_add {w c : Nat} (l : List Nat) (f g : Nat → Nat) :
    pack w (l.map f) + pack w (l.map g) * c = pack w (l.map fun T => f T + c * g T) := by
  induction l with
  | nil => simp [pack]
  | cons T l ih =>
    simp only [List.map_cons, pack]
    rw [← ih, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm c]; omega

theorem sigA_pack {w : Nat} (hw : 1 ≤ w) (l js : List Nat) : ∀ x (f : Nat → Nat), (∀ T ∈ l, f T < 2^w) →
    sigA (js.map (avoid w l)) x (pack w (l.map f)) = pack w (l.map fun T => sigA (js.map fun j => unit j T) x (f T)) := by
  induction js with
  | nil => intro x f _; rfl
  | cons j js ih =>
    intro x f hf
    have e : ∀ (m : Nat) (N : List Nat) x acc, sigA (m::N) x acc = sigA N (x/2) (if x % 2 = 0 then acc &&& m else acc) := by
      intro m N x acc
      show force (isZero (x % 2) (acc &&& m) acc) (sigA N (x/2)) = _
      rw [force_eq, isZero_eq]
    simp only [List.map_cons, e]
    split
    · rw [avoid, pack_land l f (unit j) hf (by
        intro T _; have : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by omega) hw
        unfold unit; cases T.testBit j <;> simp <;> omega)]
      exact ih _ _ fun T hT => Nat.lt_of_le_of_lt Nat.and_le_left (hf T hT)
    · exact ih _ _ hf

theorem sp_eq {w : Nat} (hw : 1 ≤ w) (k : Nat) (l : List Nat) (x : Nat) :
    sigA ((List.range k).map (avoid w l)) x (pack w (l.map fun _ => 1)) = pack w (l.map fun T => chi k T x) := by
  have : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by omega) hw
  exact sigA_pack hw l _ x (fun _ => 1) (fun _ _ => by omega)

/-- All row sets at once. `N` and `o` are tables for `sp`. -/
noncomputable def vp (N : List Nat) (o : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x a r => force x fun x => Nat.add r (Nat.mul (sigA N x o) (Nat.pow 2 a.length)))

theorem vp_eq {w : Nat} (hw : 1 ≤ w) (k : Nat) (l : List Nat) (a : List Nat) :
    vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) a = pack w (l.map fun T => rset k T a) := by
  induction a with
  | nil =>
    show 0 = _
    clear hw
    induction l with
    | nil => rfl
    | cons T l ih => simp only [List.map_cons, pack, ← ih]; rfl
  | cons x a ih =>
    show force x (fun x => Nat.add (vp _ _ a) (Nat.mul (sigA _ x _) (Nat.pow 2 a.length))) = _
    rw [force_eq, ih, sp_eq hw]
    exact pack_add l _ _

theorem vp_field {w : Nat} (hw : 1 ≤ w) {k : Nat} {l a : List Nat} (ha : a.length ≤ w) {t r : Nat}
    (h : (fld w (vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) a) t).testBit r = true) :
    ∃ T ∈ l, r < a.length ∧ ∀ j < k, T.testBit j = true → (rowAt a r).testBit j = true := by
  have b : ∀ y ∈ l.map (fun T => rset k T a), y < 2^w := by
    intro y hy; obtain ⟨T, _, rfl⟩ := List.mem_map.mp hy
    exact Nat.lt_of_lt_of_le (rset_lt k T a) (Nat.pow_le_pow_right (by omega) ha)
  rw [vp_eq hw] at h
  by_cases ht : t < l.length
  · rw [fld_pack b t (by simpa using ht)] at h
    simp only [List.getElem_map] at h
    exact ⟨l[t], List.getElem_mem ht, rset_bit k _ a r h⟩
  · rw [fld_high b (by simpa using ht)] at h; simp at h

theorem vp_field' {w : Nat} (hw : 1 ≤ w) {k : Nat} {l a : List Nat} (ha : a.length ≤ w) {t r : Nat}
    (h : (fld w (vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) a) t).testBit r = true) :
    ∃ T ∈ l, l[t]? = some T ∧ r < a.length ∧ ∀ j < k, T.testBit j = true → (rowAt a r).testBit j = true := by
  have b : ∀ y ∈ l.map (fun T => rset k T a), y < 2^w := by
    intro y hy; obtain ⟨T, _, rfl⟩ := List.mem_map.mp hy
    exact Nat.lt_of_lt_of_le (rset_lt k T a) (Nat.pow_le_pow_right (by omega) ha)
  rw [vp_eq hw] at h
  by_cases ht : t < l.length
  · rw [fld_pack b t (by simpa using ht)] at h
    simp only [List.getElem_map] at h
    exact ⟨l[t], List.getElem_mem ht, List.getElem?_eq_getElem ht, rset_bit k _ a r h⟩
  · rw [fld_high b (by simpa using ht)] at h; simp at h

/-! ### removing row sets -/

/-- Four different elements of `V` in `y`. -/
def Four (V y : Nat) : Prop := ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
  (V.testBit r1 = true ∧ V.testBit r2 = true ∧ V.testBit r3 = true ∧ V.testBit r4 = true) ∧
  (y.testBit r1 = true ∧ y.testBit r2 = true ∧ y.testBit r3 = true ∧ y.testBit r4 = true)

/-- `r` from `2^(r+1)-1`, for `r < 17`: a table over residues modulo 19. -/
noncomputable def low17 (x : Nat) : Nat := look 5 19 320490711399646458153054208 x

theorem low17_eq : ∀ r < 17, low17 (2^(r+1) - 1) = r := by decide +kernel

/-- Lowest set bit of `V < 2^16`, and the other bits. -/
noncomputable def top {α : Type} (V : Nat) (d : α) (f : Nat → Nat → α) : α :=
  isZero V d (force (Nat.sub V 1) fun p => force (Nat.xor V p) fun x => force (low17 x) fun r => force (Nat.land V p) fun V => f r V)

theorem top_cases {α : Type} (V : Nat) (d : α) (f : Nat → Nat → α) (hV : V < 2^16) : top V d f = d ∨
    ∃ r V', top V d f = f r V' ∧ V' < 2^16 ∧ V.testBit r = true ∧ ∀ s, V'.testBit s = true → r < s ∧ V.testBit s = true := by
  unfold top; simp only [isZero_eq, force_eq]
  by_cases z : V = 0
  · left; rw [if_pos z]
  · right; rw [if_neg z]
    obtain ⟨b, b1, b2, b3⟩ := low_bit V z
    have lt : b < 16 := by
      have := Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit b1) hV
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp this
    have e : low17 (Nat.xor V (Nat.sub V 1)) = b := by
      rw [show Nat.xor V (Nat.sub V 1) = 2^(b+1) - 1 from b2]; exact low17_eq b (by omega)
    rw [e]
    exact ⟨_, _, rfl, Nat.lt_of_le_of_lt Nat.and_le_left hV, b1, b3⟩

section
variable (n : Nat → Nat)

noncomputable def quad (U r1 r2 r3 r4 : Nat) : Nat :=
  Nat.xor U (Nat.land (Nat.land (Nat.land (Nat.land U (n r1)) (n r2)) (n r3)) (n r4))

theorem quad_bit {U r1 r2 r3 r4 i : Nat} (h : U.testBit i = true)
    (no : ¬ ((n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r3).testBit i = true ∧ (n r4).testBit i = true)) :
    (quad n U r1 r2 r3 r4).testBit i = true := by
  show (U ^^^ ((((U &&& n r1) &&& n r2) &&& n r3) &&& n r4)).testBit i = true
  simp only [Nat.testBit_xor, Nat.testBit_and, h]
  cases a : (n r1).testBit i <;> cases b : (n r2).testBit i <;> cases c : (n r3).testBit i <;> cases d : (n r4).testBit i <;>
    simp_all

/-- Count elements of `V` in every row set at once. -/
noncomputable def cnt (U : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ _ => U)
    (fun _ ih V o1 o2 o3 o4 => top V (Nat.xor U (Nat.land U o4)) fun r V => force (n r) fun m =>
      force (Nat.lor o4 (Nat.land o3 m)) fun o4 => force (Nat.lor o3 (Nat.land o2 m)) fun o3 =>
      force (Nat.lor o2 (Nat.land o1 m)) fun o2 => force (Nat.lor o1 m) fun o1 => ih V o1 o2 o3 o4)

theorem cnt_bit {U V0 i : Nat} (h : U.testBit i = true) (no : ¬ ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
      (V0.testBit r1 = true ∧ V0.testBit r2 = true ∧ V0.testBit r3 = true ∧ V0.testBit r4 = true) ∧
      ((n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r3).testBit i = true ∧ (n r4).testBit i = true)) :
    ∀ f V o1 o2 o3 o4 b, V < 2^16 → (∀ s, V.testBit s = true → b ≤ s ∧ V0.testBit s = true) →
      (o1.testBit i = true → ∃ r, r < b ∧ V0.testBit r = true ∧ (n r).testBit i = true) →
      (o2.testBit i = true → ∃ r1 r, r1 < r ∧ r < b ∧ V0.testBit r1 = true ∧ V0.testBit r = true ∧
        (n r1).testBit i = true ∧ (n r).testBit i = true) →
      (o3.testBit i = true → ∃ r1 r2 r, r1 < r2 ∧ r2 < r ∧ r < b ∧ V0.testBit r1 = true ∧ V0.testBit r2 = true ∧
        V0.testBit r = true ∧ (n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r).testBit i = true) →
      o4.testBit i = false → (cnt n U f V o1 o2 o3 o4).testBit i = true := by
  intro f
  induction f with
  | zero => intro V o1 o2 o3 o4 b _ _ _ _ _ _; exact h
  | succ f ih =>
    intro V o1 o2 o3 o4 b lV hV h1 h2 h3 h4
    have e : cnt n U (f+1) V o1 o2 o3 o4 = top V (Nat.xor U (Nat.land U o4)) fun r V => force (n r) fun m =>
      force (Nat.lor o4 (Nat.land o3 m)) fun o4 => force (Nat.lor o3 (Nat.land o2 m)) fun o3 =>
      force (Nat.lor o2 (Nat.land o1 m)) fun o2 => force (Nat.lor o1 m) fun o1 => cnt n U f V o1 o2 o3 o4 := rfl
    rw [e]
    rcases top_cases V _ (fun r V => force (n r) fun m =>
      force (Nat.lor o4 (Nat.land o3 m)) fun o4 => force (Nat.lor o3 (Nat.land o2 m)) fun o3 =>
      force (Nat.lor o2 (Nat.land o1 m)) fun o2 => force (Nat.lor o1 m) fun o1 => cnt n U f V o1 o2 o3 o4) lV with q | ⟨r, V', q, lV', hr, hV'⟩
    · rw [q]; show (U ^^^ (U &&& o4)).testBit i = true
      rw [Nat.testBit_xor, Nat.testBit_and, h, h4]; rfl
    · rw [q]; simp only [force_eq]
      have ⟨rb, r0⟩ := hV r hr
      have orand : ∀ a b m : Nat, (Nat.lor a (Nat.land b m)).testBit i = (a.testBit i || (b.testBit i && m.testBit i)) := by
        intro a b m; show (a ||| (b &&& m)).testBit i = _; rw [Nat.testBit_or, Nat.testBit_and]
      refine ih V' _ _ _ _ (r+1) lV' (fun s hs => ⟨(hV' s hs).1, (hV s (hV' s hs).2).2⟩) ?_ ?_ ?_ ?_
      · intro hh
        have hh : (o1 ||| n r).testBit i = true := hh
        rw [Nat.testBit_or, Bool.or_eq_true] at hh
        rcases hh with hh | hh
        · obtain ⟨s, a, b, c⟩ := h1 hh; exact ⟨s, by omega, b, c⟩
        · exact ⟨r, by omega, r0, hh⟩
      · intro hh
        rw [orand, Bool.or_eq_true, Bool.and_eq_true] at hh
        rcases hh with hh | ⟨hh, g⟩
        · obtain ⟨s, t, a, b, c⟩ := h2 hh; exact ⟨s, t, a, by omega, c⟩
        · obtain ⟨s, a, b, c⟩ := h1 hh; exact ⟨s, r, by omega, by omega, b, r0, c, g⟩
      · intro hh
        rw [orand, Bool.or_eq_true, Bool.and_eq_true] at hh
        rcases hh with hh | ⟨hh, g⟩
        · obtain ⟨s, t, u, a, a', b, c⟩ := h3 hh; exact ⟨s, t, u, a, a', by omega, c⟩
        · obtain ⟨s, t, a, b, c, c', d, d'⟩ := h2 hh
          exact ⟨s, t, r, a, by omega, by omega, c, c', r0, d, d', g⟩
      · rw [orand, h4, Bool.false_or]
        cases g : (n r).testBit i with
        | false => simp
        | true =>
          cases g3 : o3.testBit i with
          | false => rfl
          | true =>
            obtain ⟨s, t, u, a, a', b, c, c', c'', d, d', d''⟩ := h3 g3
            exact (no ⟨r, u, t, s, by omega, a', a, ⟨r0, c'', c', c⟩, g, d'', d', d⟩).elim

/-- Remove the row sets with four elements in `V`. Four elements is the common case. -/
noncomputable def kill (U V0 : Nat) : Nat :=
  force V0 fun V0 => top V0 U fun r1 V => top V U fun r2 V => top V U fun r3 V => top V U fun r4 V =>
    isZero V (quad n U r1 r2 r3 r4) (cnt n U 17 V0 0 0 0 0)

theorem kill_bit {U V i : Nat} (lV : V < 2^16) (h : U.testBit i = true) (no : ¬ ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
      (V.testBit r1 = true ∧ V.testBit r2 = true ∧ V.testBit r3 = true ∧ V.testBit r4 = true) ∧
      ((n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r3).testBit i = true ∧ (n r4).testBit i = true)) :
    (kill n U V).testBit i = true := by
  unfold kill; rw [force_eq]
  rcases top_cases V U _ lV with q | ⟨r1, V1, q, l1, h1, g1⟩ <;> rw [q]
  · exact h
  rcases top_cases V1 U _ l1 with q | ⟨r2, V2, q, l2, h2, g2⟩ <;> rw [q]
  · exact h
  rcases top_cases V2 U _ l2 with q | ⟨r3, V3, q, l3, h3, g3⟩ <;> rw [q]
  · exact h
  rcases top_cases V3 U _ l3 with q | ⟨r4, V4, q, _, h4, g4⟩ <;> rw [q]
  · exact h
  rw [isZero_eq]; split
  · apply quad_bit n h
    intro hh
    have a2 := g1 _ h2; have b2 := g2 _ h3; have c2 := g3 _ h4
    exact no ⟨r4, r3, r2, r1, c2.1, b2.1, a2.1, ⟨(g1 _ (g2 _ c2.2).2).2, (g1 _ b2.2).2, a2.2, h1⟩, hh.2.2.2, hh.2.2.1, hh.2.1, hh.1⟩
  · by_cases z : V = 0
    · subst z; simp at h1
    · exact cnt_bit n h no 17 V 0 0 0 0 0 lV (fun s hs => ⟨Nat.zero_le _, hs⟩)
        (by simp) (by simp) (by simp) (by simp)
end
end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
