import LeapsInBounds.Proofs.Zarankiewicz17.Six
import LeapsInBounds.Proofs.Zarankiewicz17.GroupL
import LeapsInBounds.Proofs.Zarankiewicz17.Facts

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! The two stored trees and the grouped search together bound the load of `k` crossing lines. -/
namespace Karp
open Z17 Z17Core Z17Core.Rect

/-- Extend a prefix with rows of size at least 7 by the tree `tr`. -/
noncomputable def sixF (sg : Nat → Nat) (k w q B P R H X n need : Nat) (go : Nat → Bool) (tr : T6) (code : Nat) : Bool :=
  dec k 17 code fun a => force (Nat.sub 16 a.length) fun L => force (Nat.add (wt k a) (Nat.mul 6 L)) fun u =>
    cond (Nat.ble need u) (cond (Nat.blt (Nat.sub u need) L) (force (onOf sg a) fun on => force (twOf sg a) fun tw => force (tieOf k a) fun ti =>
      sx k w q B P R H X (Nat.sub u need) go tr (next P R H (Nat.add tw (Nat.mul (Nat.pow 2 q) ti)) (Nat.mul B (Nat.succ n))) L ti on tw code
        (codeOf w (a.map (key k)))) (go code)) true

theorem sixF_sound {sg : Nat → Nat} {w q m P R H X n need : Nat} {go : Nat → Bool} {hs : List Nat} {M : Square} {rs cs : List I}
    (hq : 60 ≤ q) (hk : 1 ≤ cs.length) (lr : rs.length = 16) (hw : (cs.length+1) * 2^cs.length ≤ 2^w) (can : Canon M rs cs) (nd : rs.Nodup)
    (hm : q + cs.length - 1 = m)
    (hp : Holds (hsig sg q cs.length) m cs.length hs P R H X) (hn : hs.length = n)
    (ord : hs.Pairwise fun x y => key cs.length y < key cs.length x)
    (cov : ∀ x, x < 2^cs.length → bits cs.length x = 6 → x ∈ hs)
    (fit : ∀ x ∈ encode M rs cs, x < 2^cs.length ∧ sg x < 2^q)
    (trir : ∀ l, l.Perm (encode M rs cs) → Tri sg l)
    (sorted : (encode M rs cs).Pairwise fun x y => key cs.length x ≤ key cs.length y)
    (col : ∀ j, j + 1 < cs.length → cols j (encode M rs cs) = true) (hw2 : need ≤ wt cs.length (encode M rs cs)) :
    ∀ tr a t, sixF sg cs.length w q (m+1) P R H X n need go tr (codeOf cs.length a) = true →
      encode M rs cs = a.reverse ++ t → (∀ y ∈ t, bits cs.length y ≤ 6) →
      ∃ a' t', go (codeOf cs.length a') = true ∧ encode M rs cs = a'.reverse ++ t' ∧ ∀ y ∈ t', bits cs.length y ≤ 6 := by
  intro tr a t h e small
  have mem : ∀ x ∈ a, x ∈ encode M rs cs := fun x hx => by rw [e]; exact List.mem_append_left _ (List.mem_reverse.mpr hx)
  have h := dec_sound hk 17 a _ (fun x hx => (fit x (mem x hx)).1) h
  simp only [force_eq] at h
  have el : a.length + t.length = 16 := by
    have := congrArg List.length e; simp [encode, lr] at this; omega
  have L : Nat.sub 16 a.length = t.length := by show 16 - a.length = _; omega
  have wa : wt cs.length a + wt cs.length t = wt cs.length (encode M rs cs) := by rw [e]; simp [wt]
  have b := wt_le cs.length t 6 small
  have le : need ≤ wt cs.length a + 6*t.length := by omega
  rw [L, show Nat.ble need (Nat.add (wt cs.length a) (Nat.mul 6 t.length)) = true from Nat.ble_eq_true_of_le le, Bool.cond_true] at h
  have du : Nat.sub (Nat.add (wt cs.length a) (Nat.mul 6 t.length)) need = wt cs.length a + 6*t.length - need := rfl
  rw [du] at h
  cases dl : Nat.blt (wt cs.length a + 6*t.length - need) t.length with
  | false => rw [dl, Bool.cond_false] at h; exact ⟨a, t, h, e, small⟩
  | true =>
  rw [dl, Bool.cond_true] at h
  have dl : wt cs.length a + 6*t.length - need < t.length := Nat.le_of_ble_eq_true dl
  cases t with
  | nil => simp at dl
  | cons x t =>
    have fx := fit x (by rw [e]; simp)
    have st := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ sorted)).2.1)
    have x6 : bits cs.length x = 6 := by
      apply Nat.le_antisymm (small x (by simp))
      apply Nat.le_of_not_lt; intro l
      have := wt_le cs.length (x::t) 5 (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have s := st.1 z hz
          have := Quad.key_le_bits (fit z (by rw [e]; simp [hz])).1 s; omega)
      omega
    obtain ⟨j, hj, ex⟩ := List.getElem_of_mem (cov x fx.1 x6)
    have pr : (a ++ (x::t)).Perm (encode M rs cs) := by rw [e]; exact List.Perm.append_right _ (List.reverse_perm _).symm
    have z1 := disjoint_two sg (trir _ pr) (y := x) (by simp)
    have z2 : bad cs.length x &&& tieOf cs.length a = 0 := bad_free fx.1 (fun j hj => e ▸ col j hj)
    have t1 : twOf sg a < 2^q := twOf_lt sg _ fun z hz => (fit z (mem z hz)).2
    have t2 : tieOf cs.length a < 2^(cs.length-1) := by
      have := Nat.pow_pos (n := cs.length-1) (by omega : 0 < 2)
      cases a with
      | nil => show 2^(cs.length-1) - 1 < _; omega
      | cons y a =>
        apply Nat.lt_of_le_of_lt Nat.and_le_right
        apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        show 2^(cs.length-1) - 1 < _; omega
    have T : twOf sg a + 2^q * tieOf cs.length a < 2^m := by
      have a := Nat.mul_le_mul_left (2^q) t2
      rw [Nat.succ_eq_add_one, Nat.mul_succ, ← Nat.pow_add, show q + (cs.length-1) = m by omega] at a; omega
    refine sx_sound (sg := sg) (M := M) (rs := rs) (cs := cs) hq hk lr hw can nd hm hp ord cov fit trir sorted col tr _ _ a h x t e rfl (by omega) small
      (Or.inr ⟨j, hj, ex, hp.sel (by omega) T hj ?_ ?_⟩)
    · rw [ex]
      show (sg x + 2^q * bad cs.length x) &&& (twOf sg a + 2^q * tieOf cs.length a) = 0
      rw [split_land fx.2 t1, z1, z2]; simp
    · subst hn
      have := Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ hj)
      show _ < (m+1) * (hs.length+1)
      simp only [Nat.succ_eq_add_one, Nat.mul_add] at this ⊢; omega

/-- Some tree works for `code`, with the prefixes that `go` accepts. -/
def Fine (six : (Nat → Bool) → T6 → Nat → Bool) (go : Nat → Bool) (code : Nat) : Prop :=
  ∃ tr go', six go' tr code = true ∧ ∀ c, go' c = true → go c = true

/-- `go`, except for the `n` prefixes in the fields of `L`, which are checked elsewhere. `t` and `p` form
a table that gives the place of a prefix in `L`. A wrong place only means that the prefix is checked here. -/
noncomputable def skipG (go : Nat → Bool) (L n t p : Nat) (c : Nat) : Bool :=
  fb (Nat.mod (Nat.shiftRight t (Nat.mul 16 (Nat.mod c p))) 65536) fun i => cond (cond (Nat.blt i n) (Nat.beq (fld 160 L i) c) false) true (go c)

theorem skipG_sound {go : Nat → Bool} {L n t p : Nat} (h : ∀ i < n, go (fld 160 L i) = true) (c : Nat) (s : skipG go L n t p c = true) : go c = true := by
  unfold skipG at s; rw [fb_eq] at s
  generalize Nat.mod (Nat.shiftRight t (Nat.mul 16 (Nat.mod c p))) 65536 = i at s
  cases e : cond (Nat.blt i n) (Nat.beq (fld 160 L i) c) false with
  | false => rw [e] at s; exact s
  | true =>
    obtain ⟨a, b⟩ := cond_and e
    rw [← Nat.eq_of_beq_eq_true b]; exact h i (Nat.le_of_ble_eq_true a)

/-- The fields of `L` up to number `b` are accepted. -/
def Goes (go : Nat → Bool) (L b : Nat) : Prop := ∀ i < b, go (fld 160 L i) = true
theorem Goes.nil {go : Nat → Bool} {L : Nat} : Goes go L 0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem Goes.step {go : Nat → Bool} {L a n : Nat} (h : Goes go L a) (u : upto (fun i => go (fld 160 L i)) n a = true) : Goes go L (a+n) := fun i l => by
  by_cases c : i < a
  · exact h i c
  · exact upto_sound n a u i (by omega) l

theorem asc_of {sg : Nat → Nat} {q k : Nat} {p : Pool} {l : List Nat} (hl : Holds sg q k l p.P p.R p.H p.X) (ln : p.n = l.length)
    (s : l.Pairwise (· < ·)) (ps : List Nat) (h : Holds sg q k ps p.P p.R p.H p.X) (n : ps.length = p.n) : ps.Pairwise (· < ·) := by
  have : ps = l := by
    refine List.ext_getElem (by omega) fun i h1 h2 => ?_
    exact (h.cell h1).symm.trans (hl.cell h2)
  rw [this]; exact s

theorem search_cap6 {k w q m W F cnt need P R H X P6 R6 H6 X6 n6 : Nat} {l4 hs h6 : List Nat} {six : Pool} {rest : List Pool}
    {fd wd tx st : Nat → Nat} {q4 : Nat → Nat → Nat} {ts : List Nat} {leaf : Nat → List Nat → Bool} {tree : Tr}
    (hq : l4.length = q) (q63 : 63 ≤ q) (hk : 1 ≤ k) (hm : q + k - 1 = m) (h4 : ∀ T ∈ l4, 4 ≤ bits k T)
    (hp : Holds (hsig (sg4 k l4) q k) m k hs P R H X)
    (ord : hs.Pairwise fun x y => key k y < key k x) (cov : ∀ x, x < 2^k → 7 ≤ bits k x → x ∈ hs)
    (hp6 : Holds (hsig (sg4 k l4) q k) m k h6 P6 R6 H6 X6) (ln6 : h6.length = n6)
    (ord6 : h6.Pairwise fun x y => key k y < key k x) (cov6 : ∀ x, x < 2^k → bits k x = 6 → x ∈ h6)
    (hwd : ∀ x b, (wd x).testBit b = true → b % 64 = 0 ∧ (sg4 k l4 x).testBit (b/64) = true)
    (hq4 : ∀ x, x < 2^k → bits k x = 6 → ∀ j < 15, (sg4 k l4 x).testBit (q4 x j) = true)
    (asc : ∀ ps : List Nat, Holds (sg4 k l4) q k ps six.P six.R six.H six.X → ps.length = six.n → ps.Pairwise (· < ·))
    (ch : Chain (sg4 k l4) q k (six::rest) 0) (big : 97 ≤ need) (hw : (k+1) * 2^k ≤ 2^w)
    (ht : hv k w q (m+1) W F cnt P R H X tree (next P R H (2^q * (2^(k-1)-1)) ((m+1)*(hs.length+1))) 16 need (2^(k-1)-1) 0 0 1 1 = true)
    (hl : ∀ f < cnt, Fine (fun go tr code => sixF (sg4 k l4) k w q (m+1) P6 R6 H6 X6 n6 need go tr code) (lightG (sg4 k l4) wd q4 k q (q+1) (2^(q+1)) fd tx st ts need leaf six rest) (fld W F f))
    {M : Square} (free : Free M) {a : I} {cs : List I} (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) (len : cs.length = k)
    (hleaf : ∀ r c d, c.Perm cs → (a::r).Perm ids → wt k (encode M r c) = need + d → leaf d (encode M r c) = true → False) :
    (cs.map (deg (tr M))).sum < need + k := by
  have q60 : 60 ≤ q := by omega
  apply Nat.lt_of_not_le; intro ge
  obtain ⟨r, c, pc, pr, can, F4, lr, wS⟩ := form M free a cs hc hit
  subst len
  have lc := pc.length_eq
  have nd := pr.symm.nodup distinct
  have nr := (List.nodup_cons.mp nd).2
  have hit' : ∀ j ∈ c, M a j = true := fun j hj => hit j (pc.subset hj)
  have trir : ∀ l, l.Perm (encode M r c) → Tri (sg4 cs.length l4) l := by
    intro l hl x y z sub
    obtain ⟨r', t, p', e⟩ := select (fun i => mask (M i) c) l [] r (by simpa [encode] using hl)
    have nd' : (a::r').Nodup := by
      have len := hl.length_eq
      have : t = [] := by
        have a1 := p'.length_eq; rw [← e] at len
        simp [encode] at len a1; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ((by simpa using p' : r'.Perm r).symm.cons a).nodup nd
    have s := safeCore free nd' (pc.symm.nodup hc) hit' x y z (by rw [← e] at sub; exact sub)
    rw [lc] at s
    exact sg4_triple h4 s
  have sgl : ∀ x, sg4 cs.length l4 x < 2^q := fun x => hq ▸ sg4_lt _ _ x
  have dom : ∀ x ∈ encode M r c, x < 2^cs.length := F4.domain
  have el : (encode M r c).length = 16 := by simp [encode, lr]
  -- a heavy row exists
  cases hh : encode M r c with
  | nil => rw [hh] at el; simp at el
  | cons x t =>
    have sorted := F4.sorted
    have x7 : 7 ≤ bits cs.length x := by
      apply Nat.le_of_not_lt; intro lt
      have all : ∀ y ∈ encode M r c, bits cs.length y ≤ 6 := by
        intro y hy; rw [hh] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · rw [hh] at sorted
          have := Quad.key_le_bits (dom y (by rw [hh]; simp [hy])) ((List.pairwise_cons.mp sorted).1 y hy); omega
      have := wt_le cs.length _ 6 all
      rw [el] at this; omega
    have xl := dom x (by rw [hh]; simp)
    obtain ⟨i, hi, ex⟩ := List.getElem_of_mem (cov x xl x7)
    have t1 : (2:Nat)^q * (2^(cs.length-1) - 1) < 2^m := by
      have := Nat.pow_pos (n := cs.length-1) (by omega : 0 < 2)
      have e : 2^m = 2^q * 2^(cs.length-1) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
    have loc : Loc m hs (next P R H (2^q * (2^(cs.length-1)-1)) ((m+1)*(hs.length+1))) x i := by
      refine ⟨hi, ex, hp.sel (by omega) t1 hi ?_ ?_⟩
      · rw [ex]
        have z := bad_free (k := cs.length) (a := []) (t := t) xl (fun j hj => by
          have := F4.aligned j hj; rw [hh] at this; simpa using this)
        have := split_land (B := q) (v := bad cs.length x) (w := 0) (z := tieOf cs.length []) (sgl x) (Nat.pow_pos (by omega))
        rw [z] at this; simpa [hsig, tieOf] using this
      · have := Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ hi)
        simp only [Nat.succ_eq_add_one, Nat.mul_add] at this ⊢; omega
    have res := hv_sound (sg := sg4 cs.length l4) (cs := c) (rs := r) (M := M) q60 (by rw [lc]; exact hk) lr (w := w) (by rw [lc]; exact hw) can nr (by rw [lc]; exact hm)
      (by rw [lc]; exact hp) (by rw [lc]; exact ord) (by rw [lc]; exact cov) (by rw [lc]; exact fun x hx => ⟨dom x hx, sgl x⟩)
      (fun x _ => sgl x) (trir _ (.refl _)) trir (by rw [lc]; exact sorted) (by rw [lc]; exact F4.aligned) tree _ 16 need []
      (by rw [lc]; exact ht) x t (by rw [hh]; rfl) (by rw [← hh]; exact el) (by rw [lc, ← hh]; omega) ⟨i, loc⟩
    obtain ⟨f, a', t', fl, fe, e, small⟩ := res
    rw [lc] at fe small
    obtain ⟨tr, go', h, imp⟩ := hl f fl
    replace h : sixF (sg4 cs.length l4) cs.length w q (m+1) P6 R6 H6 X6 n6 need go' tr (fld W F f) = true := h
    rw [fe] at h
    obtain ⟨a', t', h, e, small⟩ := sixF_sound (m := m) (need := need) (sg := sg4 cs.length l4) (cs := c) (rs := r) (M := M) q60 (by rw [lc]; exact hk) lr (w := w) (by rw [lc]; exact hw) can nr (by rw [lc]; exact hm)
      (by rw [lc]; exact hp6) ln6 (by rw [lc]; exact ord6) (by rw [lc]; exact cov6) (by rw [lc]; exact fun x hx => ⟨dom x hx, sgl x⟩)
      trir (by rw [lc]; exact sorted) (by rw [lc]; exact F4.aligned) (by rw [lc]; omega) tr a' t' (by rw [lc]; exact h) e (by rw [lc]; exact small)
    replace h := imp _ h
    rw [lc] at h small
    have perm' : ∀ {l l' : List Nat}, l.Perm l' → l.Perm (encode M r c) → l'.Perm (encode M r c) := fun p q => p.symm.trans q
    have pa : (a' ++ t').Perm (encode M r c) := by rw [e]; exact List.Perm.append_right _ (List.reverse_perm _).symm
    have wa : wt cs.length a' + wt cs.length t' = wt cs.length (encode M r c) := by
      rw [e]; simp [wt]
    refine lightG_sound (Q := fun l => l.Perm (encode M r c)) q63 hk perm' (fun {l} h => trir l h)
      (fun h x hx => ⟨sgl x, dom x (h.subset hx)⟩) hwd hq4 ?_ asc ch a' t' h ?_ pa small (by omega) ?_
    · intro d l wl hl hQ
      obtain ⟨r', t, p', e'⟩ := select (fun i => mask (M i) c) l [] r (by simpa [encode] using hQ)
      have : t = [] := by
        have a1 := p'.length_eq; have len := hQ.length_eq; rw [← e'] at len
        simp [encode] at len a1; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have p' : r'.Perm r := by simpa using p'
      exact hleaf r' c d pc ((p'.cons a).trans pr) (by rw [encode, e']; exact wl) (by rw [encode, e']; exact hl)
    · have := pa.length_eq; rw [el] at this; simpa using this
    · intro x hx b6 y hy b6'
      have s := (List.pairwise_append.mp (e ▸ sorted)).2.2 x (List.mem_reverse.mpr (List.mem_of_mem_head? hx)) y hy
      have s : (cs.length - bits cs.length x) * 2^cs.length + x ≤ (cs.length - bits cs.length y) * 2^cs.length + y := s
      rw [b6, b6'] at s; omega

/-- Check the prefixes from number `f` on, one for each tree. -/
noncomputable def runT (W F : Nat) (chk : T6 → Nat → Bool) : List T6 → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun t _ ih f => force f fun f => cond (chk t (fld W F f)) (ih (Nat.succ f)) false)

theorem runT_sound {W F : Nat} {chk : T6 → Nat → Bool} : ∀ l s, runT W F chk l s = true →
    ∀ f, s ≤ f → f < s + l.length → ∃ tr, chk tr (fld W F f) = true := by
  intro l
  induction l with
  | nil => intro s _ f a b; simp at b; omega
  | cons t l ih =>
    intro s h f a b
    replace h : force s (fun f => cond (chk t (fld W F f)) (runT W F chk l (Nat.succ f)) false) = true := h
    rw [force_eq] at h
    obtain ⟨h1, h2⟩ := cond_and h
    by_cases e : f = s
    · exact ⟨t, e ▸ h1⟩
    · exact ih (s+1) h2 f (by omega) (by simp at b; omega)

/-- The prefixes from `a` to `b-1` satisfy `P`. -/
def Part (W F : Nat) (P : Nat → Prop) (a b : Nat) : Prop := ∀ f, a ≤ f → f < b → P (fld W F f)
theorem Part.nil {W F : Nat} {P : Nat → Prop} : Part W F P 0 0 := fun f _ h => absurd h (Nat.not_lt_zero f)
theorem Part.step {W F : Nat} {six : (Nat → Bool) → T6 → Nat → Bool} {go : Nat → Bool} {a b : Nat} {l : List T6} (p : Part W F (Fine six go) 0 a)
    (h : runT W F (six go) l a = true) (e : a + l.length = b) : Part W F (Fine six go) 0 b := fun f _ lt => by
  by_cases c : f < a
  · exact p f (Nat.zero_le _) c
  · obtain ⟨tr, h⟩ := runT_sound l a h f (by omega) (by omega)
    exact ⟨tr, go, h, fun _ h => h⟩
/-- One prefix, whose completions are in the fields of `L`. -/
theorem Part.split {W F : Nat} {six : (Nat → Bool) → T6 → Nat → Bool} {go : Nat → Bool} {a b : Nat} {l : List T6} (p : Part W F (Fine six go) 0 a)
    {L n t q : Nat} (hg : Goes go L n) (h : runT W F (six (skipG go L n t q)) l a = true) (e : a + l.length = b) :
    Part W F (Fine six go) 0 b := fun f _ lt => by
  by_cases c : f < a
  · exact p f (Nat.zero_le _) c
  · obtain ⟨tr, h⟩ := runT_sound l a h f (by omega) (by omega)
    exact ⟨tr, _, h, skipG_sound hg⟩

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
