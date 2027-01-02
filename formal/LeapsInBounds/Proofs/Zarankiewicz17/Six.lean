import LeapsInBounds.Proofs.Zarankiewicz17.Heavy
import LeapsInBounds.Proofs.Zarankiewicz17.Search

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
Rows of size 6 in the symmetry tree. After the rows of size at least 7 are fixed, a prefix
with a large light-row search is extended by rows of size 6, and prefixes that a relabelling
makes smaller are dropped. Each remaining prefix goes to the light-row search `go`.
-/
namespace Karp
open Z17 Z17Core Z17Core.Rect

inductive T6 where
  | stop
  | all
  | wit (i : Nat) (s : Sw) (rho : List Nat) (next : T6)
  | fin (i : Nat) (next : T6)
  | node (i : Nat) (child next : T6)

section
variable (k w q B P R H X d : Nat) (go : Nat → Bool)

/-- State: candidates, rows left, ties, once, twice, code of the prefix, its keys. `d` is the slack. -/
noncomputable def sx : T6 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  T6.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun S _ _ _ _ _ _ => Nat.blt S (Nat.pow 2 B))
    (fun _ _ _ _ _ code _ => go code)
    (fun i s rho _ ih S L ti on tw code kc => isZero i false
      (force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)))) fun kc' =>
        cond (lower k w (ones w (Nat.sub 17 L)) (Nat.sub 17 L) kc' s rho)
          (force (Nat.xor S (Nat.pow 2 (pos B i))) fun S => ih S L ti on tw code kc) false))
    (fun i _ ih S L ti on tw code kc => isZero i false
      (cond (force (Nat.add (Nat.mul code (Nat.pow 2 k)) (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k))) go)
        (force (Nat.xor S (Nat.pow 2 (pos B i))) fun S => ih S L ti on tw code kc) false))
    (fun i _ _ ihc ihn S L ti on tw code kc => isZero i false
      (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        force (pos B i) fun b => force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q)) fun g =>
        force (Nat.sub L 1) fun L' =>
        force (Nat.add (Nat.mul code (Nat.pow 2 k)) x) fun code' => force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k x)) fun kc' =>
        force (Nat.lor tw (Nat.land on g)) fun tw' => force (Nat.lor on g) fun on' =>
        force (Nat.land ti (tie k x)) fun ti' =>
        cond (Nat.blt d L')
          (cond (force (next P R H (Nat.add tw' (Nat.mul (Nat.pow 2 q) ti')) (Nat.succ b)) fun S => ihc S L' ti' on' tw' code' kc')
            (force (Nat.xor S (Nat.pow 2 b)) fun S => ihn S L ti on tw code kc) false) false))

theorem sx_wit (i : Nat) (s : Sw) (rho : List Nat) (n : T6) (S L ti on tw code kc : Nat) :
    sx k w q B P R H X d go (.wit i s rho n) S L ti on tw code kc =
      if i = 0 then false else
        cond (lower k w (ones w (17 - L)) (17 - L) (kc * 2^w + key k (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k))) s rho)
          (sx k w q B P R H X d go n (S ^^^ 2^pos B i) L ti on tw code kc) false := by
  have e : sx k w q B P R H X d go (.wit i s rho n) S L ti on tw code kc =
    isZero i false
      (force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)))) fun kc' =>
        cond (lower k w (ones w (Nat.sub 17 L)) (Nat.sub 17 L) kc' s rho)
          (force (Nat.xor S (Nat.pow 2 (pos B i))) fun S => sx k w q B P R H X d go n S L ti on tw code kc) false) := rfl
  rw [e]; simp only [force_eq, isZero_eq]; rfl

theorem sx_fin (i : Nat) (n : T6) (S L ti on tw code kc : Nat) :
    sx k w q B P R H X d go (.fin i n) S L ti on tw code kc =
      if i = 0 then false else
        cond (go (code * 2^k + Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)))
          (sx k w q B P R H X d go n (S ^^^ 2^pos B i) L ti on tw code kc) false := by
  have e : sx k w q B P R H X d go (.fin i n) S L ti on tw code kc = isZero i false
      (cond (force (Nat.add (Nat.mul code (Nat.pow 2 k)) (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k))) go)
        (force (Nat.xor S (Nat.pow 2 (pos B i))) fun S => sx k w q B P R H X d go n S L ti on tw code kc) false) := rfl
  rw [e]; simp only [force_eq, isZero_eq]; rfl

theorem sx_node (i : Nat) (c n : T6) (S L ti on tw code kc : Nat) (x g : Nat)
    (hx : Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k) = x)
    (hg : Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q) = g)
    (h : sx k w q B P R H X d go (.node i c n) S L ti on tw code kc = true) : i ≠ 0 ∧ d < L - 1 ∧
    sx k w q B P R H X d go c (next P R H ((tw ||| (on &&& g)) + 2^q * (ti &&& tie k x)) (pos B i + 1)) (L-1)
      (ti &&& tie k x) (on ||| g) (tw ||| (on &&& g)) (code * 2^k + x) (kc * 2^w + key k x) = true ∧
    sx k w q B P R H X d go n (S ^^^ 2^pos B i) L ti on tw code kc = true := by
  have e : sx k w q B P R H X d go (.node i c n) S L ti on tw code kc = isZero i false
      (force (Nat.mod (Nat.shiftRight X (Nat.mul k i)) (Nat.pow 2 k)) fun x =>
        force (pos B i) fun b => force (Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 q)) fun g =>
        force (Nat.sub L 1) fun L' =>
        force (Nat.add (Nat.mul code (Nat.pow 2 k)) x) fun code' => force (Nat.add (Nat.mul kc (Nat.pow 2 w)) (key k x)) fun kc' =>
        force (Nat.lor tw (Nat.land on g)) fun tw' => force (Nat.lor on g) fun on' =>
        force (Nat.land ti (tie k x)) fun ti' =>
        cond (Nat.blt d L')
          (cond (force (next P R H (Nat.add tw' (Nat.mul (Nat.pow 2 q) ti')) (Nat.succ b)) fun S =>
              sx k w q B P R H X d go c S L' ti' on' tw' code' kc')
            (force (Nat.xor S (Nat.pow 2 b)) fun S => sx k w q B P R H X d go n S L ti on tw code kc) false) false) := rfl
  rw [e] at h; simp only [force_eq, isZero_eq] at h
  split at h
  · simp at h
  rename_i nz
  rw [hx, hg] at h
  obtain ⟨h1, h⟩ := cond_and h
  obtain ⟨h2, h3⟩ := cond_and h
  exact ⟨nz, Nat.le_of_ble_eq_true h1, h2, h3⟩
end

theorem sx_sound {sg : Nat → Nat} {w q m P R H X d : Nat} {go : Nat → Bool} {hs : List Nat} {M : Square} {rs cs : List I}
    (hq : 60 ≤ q) (hk : 1 ≤ cs.length) (lr : rs.length = 16) (hw : (cs.length+1) * 2^cs.length ≤ 2^w) (can : Canon M rs cs) (nd : rs.Nodup)
    (hm : q + cs.length - 1 = m)
    (hp : Holds (hsig sg q cs.length) m cs.length hs P R H X)
    (ord : hs.Pairwise fun x y => key cs.length y < key cs.length x)
    (cov : ∀ x, x < 2^cs.length → bits cs.length x = 6 → x ∈ hs)
    (fit : ∀ x ∈ encode M rs cs, x < 2^cs.length ∧ sg x < 2^q)
    (trir : ∀ l, l.Perm (encode M rs cs) → Tri sg l)
    (sorted : (encode M rs cs).Pairwise fun x y => key cs.length x ≤ key cs.length y)
    (col : ∀ j, j + 1 < cs.length → cols j (encode M rs cs) = true) :
    ∀ tr S L a, sx cs.length w q (m+1) P R H X d go tr S L (tieOf cs.length a) (onOf sg a) (twOf sg a)
        (codeOf cs.length a) (codeOf w (a.map (key cs.length))) = true →
      ∀ x t, encode M rs cs = a.reverse ++ x::t → (x::t).length = L → 6*L ≤ wt cs.length (x::t) + d →
      (∀ y ∈ x::t, bits cs.length y ≤ 6) → (tr = .all ∨ ∃ i, Loc m hs S x i) →
      ∃ a' t', go (codeOf cs.length a') = true ∧ encode M rs cs = a'.reverse ++ t' ∧ ∀ y ∈ t', bits cs.length y ≤ 6 := by
  have kw : cs.length ≤ w := by
    have h := hw; rw [Nat.add_mul, Nat.one_mul] at h
    exact (Nat.pow_le_pow_iff_right (by omega)).mp (by omega : 2^cs.length ≤ 2^w)
  have kfit : ∀ x, x < 2^cs.length → key cs.length x < 2^w := by
    intro x hx
    refine Nat.lt_of_lt_of_le ?_ hw
    show (cs.length - bits cs.length x) * 2^cs.length + x < _
    have := Nat.mul_le_mul_right (2^cs.length) (Nat.sub_le cs.length (bits cs.length x))
    rw [Nat.add_mul, Nat.one_mul]; omega
  have el : (encode M rs cs).length = 16 := by simp [encode, lr]
  intro tr
  induction tr with
  | stop =>
    intro S L a h x t _ _ _ _ loc
    obtain ⟨i, hi, _, hb⟩ := loc.resolve_left (by simp)
    have := small_bit h hb
    rw [div_field] at this; omega
  | all => intro S L a h x t e _ _ small _; exact ⟨a, x::t, h, e, small⟩
  | wit c s rho n ih =>
    intro S L a h x t e len hw small loc
    obtain ⟨i, hi, ex, hb⟩ := loc.resolve_left (by simp)
    rw [sx_wit] at h
    split at h
    · simp at h
    · rename_i nz
      obtain ⟨n', rfl⟩ : ∃ n, c = n+1 := ⟨c - 1, by omega⟩
      obtain ⟨h1, h2⟩ := cond_and h
      rcases top_bit n' hb with b | eq
      · exact ih _ L a h2 x t e len hw small (Or.inr ⟨i, hi, ex, b⟩)
      · subst eq
        rw [hp.cell hi, ex] at h1
        exact (not_lower can nd (a := x::a) (t := t) kw (fun y hy => kfit y (fit y (by rw [e]; simp at hy ⊢; rcases hy with h | h <;> simp [h])).1)
          (by rw [e]; simp) (by rw [show (x::a).length = 17 - L by rw [e] at el; simp at el len ⊢; omega]; exact h1)).elim
  | fin c n ih =>
    intro S L a h x t e len hw small loc
    obtain ⟨i, hi, ex, hb⟩ := loc.resolve_left (by simp)
    rw [sx_fin] at h
    split at h
    · simp at h
    · rename_i nz
      obtain ⟨n', rfl⟩ : ∃ n, c = n+1 := ⟨c - 1, by omega⟩
      obtain ⟨h1, h2⟩ := cond_and h
      rcases top_bit n' hb with b | eq
      · exact ih _ L a h2 x t e len hw small (Or.inr ⟨i, hi, ex, b⟩)
      · subst eq
        rw [hp.cell hi, ex] at h1
        exact ⟨x::a, t, h1, by rw [e]; simp, fun y hy => small y (by simp [hy])⟩
  | node v c n ihc ihn =>
    intro S L a h x t e len hw small loc
    obtain ⟨i, hi, ex, hb⟩ := loc.resolve_left (by simp)
    have nz := (sx_node _ _ _ _ _ _ _ _ _ _ v c n S L _ _ _ _ _ _ _ rfl rfl h).1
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
      obtain ⟨_, dl, h2, _⟩ := sx_node _ _ _ _ _ _ _ _ _ _ _ c n S L _ _ _ _ _ x (sg x) (by rw [hp.cell hi, ex]) hg h
      have wx : wt cs.length (x::t) = bits cs.length x + wt cs.length t := by simp [wt]
      have x6 := small x (by simp)
      have e' : encode M rs cs = (x::a).reverse ++ t := by rw [e]; simp
      have st := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sorted)).2.1)
      have lt : t.length = L - 1 := by simp at len; omega
      have hw' : 6*(L-1) ≤ wt cs.length t + d := by omega
      cases t with
      | nil => simp at lt; omega
      | cons y t =>
        have fy := fit y (by rw [e]; simp)
        have small' : ∀ z ∈ y::t, bits cs.length z ≤ 6 := fun z hz => small z (by simp at hz ⊢; rcases hz with h | h <;> simp [h])
        have y6 : bits cs.length y = 6 := by
          apply Nat.le_antisymm (small' y (by simp))
          apply Nat.le_of_not_lt; intro l
          have := wt_le cs.length (y::t) 5 (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · omega
            · have s := (List.pairwise_cons.mp st.2).1 z hz
              have := Quad.key_le_bits (fit z (by rw [e]; simp [hz])).1 s; omega)
          rw [lt] at this; omega
        obtain ⟨j, hj, ey⟩ := List.getElem_of_mem (cov y fy.1 y6)
        have ji : j ≤ i := by
          apply Nat.le_of_not_lt; intro lt
          have o := List.pairwise_iff_getElem.mp ord i j hi hj lt
          rw [ex, ey] at o
          have := st.1 y (by simp); omega
        refine ihc _ (L-1) (x::a) h2 y t e' (by omega) hw' small' (Or.inr ⟨j, hj, ey, ?_⟩)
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
      exact ihn _ L a (sx_node _ _ _ _ _ _ _ _ _ _ _ c n S L _ _ _ _ _ _ _ rfl rfl h).2.2.2 x t e len hw small (Or.inr ⟨i, hi, ex, b2⟩)

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
