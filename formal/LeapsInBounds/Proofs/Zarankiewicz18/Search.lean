import LeapsInBounds.Proofs.Zarankiewicz18.Cap

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! The stored tree and the light search together bound the load of `k` crossing lines. -/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

/-- Minimal form of a core, keeping track of the order of rows. -/
theorem form (M : Square) (free : Free M) (a : I) (cs : List I) (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) :
    ∃ r c : List I, c.Perm cs ∧ (a::r).Perm ids ∧ Canon M r c ∧ Form cs.length (encode M r c) ∧ r.length = 17 ∧
      wt cs.length (encode M r c) + cs.length = (cs.map (deg (tr M))).sum := by
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp (allIds a)
  have p : ids.Perm (a::(u++v)) := e ▸ move u v a
  obtain ⟨r,c,pr,pc,can⟩ := canonical M (u++v) cs
  have q := p.trans (pr.symm.cons a)
  have nd := q.nodup distinct
  have hit' : ∀ j ∈ c, M a j = true := fun j hj => hit j (pc.subset hj)
  have t : (cs.map (deg (tr M))).sum = tot ids (fun i => (cs.filter (M i)).length) := swapCount cs ids (tr M)
  have s := permSum (q.map (fun i => (cs.filter (M i)).length))
  refine ⟨r,c,pc,q.symm,can, ?_, ?_, ?_⟩
  · rw [← pc.length_eq]
    refine ⟨?_,safeCore free nd (pc.symm.nodup hc) hit',rowOrder can,colOrder can⟩
    intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact fits _ _
  · have := q.length_eq
    simp [ids] at this; omega
  · rw [t]; unfold wt; rw [← pc.length_eq,encodeTotal]
    have eq : (fun i => (c.filter (M i)).length) = (fun i => (cs.filter (M i)).length) :=
      funext fun i => (pc.filter (M i)).length_eq
    rw [eq,pc.length_eq]
    simp only [List.map_cons,List.sum_cons,List.filter_eq_self.mpr hit] at s
    exact (Nat.add_comm _ _).trans s.symm

/-! ### signatures of four-sets -/

noncomputable def sg4 (k : Nat) (l : List Nat) (x : Nat) : Nat := sigA ((List.range k).map (avoid 1 l)) x (pack 1 (l.map fun _ => 1))

theorem pack1_bit {l : List Nat} (h : ∀ x ∈ l, x < 2) {i : Nat} (b : (pack 1 l).testBit i = true) :
    ∃ hi : i < l.length, l[i].testBit 0 = true := by
  induction l generalizing i with
  | nil => simp [pack] at b
  | cons x l ih =>
    rw [pack, split_bit (h x (by simp))] at b
    cases i with
    | zero => exact ⟨by simp, by simpa using b⟩
    | succ i =>
      rw [if_neg (by omega)] at b
      obtain ⟨hi, e⟩ := ih (fun y hy => h y (by simp [hy])) b
      exact ⟨by simp; omega, by simpa using e⟩

theorem sg4_lt (k : Nat) (l : List Nat) (x : Nat) : sg4 k l x < 2^l.length := by
  unfold sg4; apply sigA_lt
  have := pack_lt (B := 1) (l.map fun _ => 1) (by intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; decide)
  simpa using this

theorem sg4_triple {k : Nat} {l : List Nat} (h4 : ∀ T ∈ l, 4 ≤ bits k T) {x y z : Nat} (h : bits k (x &&& y &&& z) ≤ 3) :
    sg4 k l x &&& sg4 k l y &&& sg4 k l z = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  cases e : (sg4 k l x &&& sg4 k l y &&& sg4 k l z).testBit i with
  | false => rfl
  | true =>
    exfalso
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at e
    have get : ∀ x, (sg4 k l x).testBit i = true → ∃ hi : i < l.length, ∀ j < k, l[i].testBit j = true → x.testBit j = true := by
      intro x hx
      unfold sg4 at hx
      rw [sp_eq (by omega)] at hx
      obtain ⟨hi, b⟩ := pack1_bit (by intro y hy; obtain ⟨T, _, rfl⟩ := List.mem_map.mp hy; have := chi_le k T x; omega) hx
      simp only [List.getElem_map] at b
      exact ⟨by simpa using hi, chi_sub b⟩
    obtain ⟨hi, a⟩ := get x e.1.1
    obtain ⟨_, b⟩ := get y e.1.2
    obtain ⟨_, c⟩ := get z e.2
    have := Quad.bits_mono k l[i] (x &&& y &&& z) fun j hj t => by
      simp [Nat.testBit_and, a j hj t, b j hj t, c j hj t]
    have := h4 _ (List.getElem_mem hi)
    omega

theorem search_cap {k w q m W F cnt need P R H X : Nat} {l4 hs : List Nat} {six : Pool} {rest : List Pool}
    {fd : Nat → Nat} {leaf : Nat → List Nat → Bool} {tree : Tr}
    (hq : l4.length = q) (q60 : 60 ≤ q) (hk : 1 ≤ k) (hm : q + k - 1 = m) (h4 : ∀ T ∈ l4, 4 ≤ bits k T)
    (hp : Holds (hsig (sg4 k l4) q k) m k hs P R H X)
    (ord : hs.Pairwise fun x y => key k y < key k x) (cov : ∀ x, x < 2^k → 7 ≤ bits k x → x ∈ hs)
    (ch : Chain (sg4 k l4) q k (six::rest) 0) (big : 103 ≤ need) (hw : (k+1) * 2^k ≤ 2^w)
    (ht : hv k w q (m+1) W F cnt P R H X tree (next P R H (2^q * (2^(k-1)-1)) ((m+1)*(hs.length+1))) 17 need (2^(k-1)-1) 0 0 1 1 = true)
    (hl : ∀ f < cnt, light (sg4 k l4) k q (q+1) (2^(q+1)) fd need leaf six rest (fld W F f) = true)
    {M : Square} (free : Free M) {a : I} {cs : List I} (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) (len : cs.length = k)
    (hleaf : ∀ r c d, c.Perm cs → (a::r).Perm ids → wt k (encode M r c) = need + d → leaf d (encode M r c) = true → False) :
    (cs.map (deg (tr M))).sum < need + k := by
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
  have el : (encode M r c).length = 17 := by simp [encode, lr]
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
      (fun x _ => sgl x) (trir _ (.refl _)) trir (by rw [lc]; exact sorted) (by rw [lc]; exact F4.aligned) tree _ 17 need []
      (by rw [lc]; exact ht) x t (by rw [hh]; rfl) (by rw [← hh]; exact el) (by rw [lc, ← hh]; omega) ⟨i, loc⟩
    obtain ⟨f, a', t', fl, fe, e, small⟩ := res
    rw [lc] at fe small
    have h := hl f fl
    rw [fe] at h
    have perm' : ∀ {l l' : List Nat}, l.Perm l' → l.Perm (encode M r c) → l'.Perm (encode M r c) := fun p q => p.symm.trans q
    have pa : (a' ++ t').Perm (encode M r c) := by rw [e]; exact List.Perm.append_right _ (List.reverse_perm _).symm
    have wa : wt cs.length a' + wt cs.length t' = wt cs.length (encode M r c) := by
      rw [e]; simp [wt]
    refine light_sound (Q := fun l => l.Perm (encode M r c)) q60 hk perm' (fun {l} h => trir l h)
      (fun h x hx => ⟨sgl x, dom x (h.subset hx)⟩) ?_ ch a' t' h ?_ pa small (by omega)
    · intro d l wl hl hQ
      obtain ⟨r', t, p', e'⟩ := select (fun i => mask (M i) c) l [] r (by simpa [encode] using hQ)
      have : t = [] := by
        have a1 := p'.length_eq; have len := hQ.length_eq; rw [← e'] at len
        simp [encode] at len a1; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have p' : r'.Perm r := by simpa using p'
      exact hleaf r' c d pc ((p'.cons a).trans pr) (by rw [encode, e']; exact wl) (by rw [encode, e']; exact hl)
    · have := pa.length_eq; rw [el] at this; simpa using this

/-- Total weight of the other rows on the outside columns. -/
theorem outside_total {M : Square} {a : I} {r cs os : List I} (pr : (a::r).Perm ids) (pc : (cs ++ os).Perm ids)
    (hit : ∀ j ∈ cs, M a j = true) :
    weight M + cs.length = (cs.map (deg (tr M))).sum + (os.map fun o => (r.filter fun i => M i o).length).sum + deg M a := by
  have w : weight M = (ids.map (deg (tr M))).sum := (transposeWeight M).symm
  have s := permSum (pc.map (deg (tr M)))
  rw [List.map_append, List.sum_append] at s
  have e : ∀ o, deg (tr M) o = (if M a o then 1 else 0) + (r.filter fun i => M i o).length := by
    intro o
    have := (pr.filter (fun i => M i o)).length_eq
    show (ids.filter fun i => M i o).length = _
    rw [← this, List.filter_cons]; split <;> simp <;> omega
  have d : deg M a = (cs.filter (M a)).length + (os.filter (M a)).length := by
    have := (pc.filter (M a)).length_eq; rw [List.filter_append, List.length_append] at this; exact this.symm
  rw [List.filter_eq_self.mpr hit] at d
  have o1 : (os.map (deg (tr M))).sum = (os.map fun o => (r.filter fun i => M i o).length).sum + (os.filter (M a)).length := by
    clear s pc d
    induction os with
    | nil => simp
    | cons o os ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih, e o]
      cases M a o <;> simp <;> omega
  omega

end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
