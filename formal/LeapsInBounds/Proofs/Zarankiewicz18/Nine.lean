import LeapsInBounds.Proofs.Zarankiewicz18.Seed9

namespace LeapsInBounds.Proofs.Zarankiewicz18
namespace Z18Eq196.Quad
open Z18 Rect

theorem pref {w n : Nat} {l : List Nat} (F : Form w l) : Form w (l.take n) := by
  have h := List.take_sublist n l
  refine ⟨fun m hm => F.domain m (h.subset hm), fun i j k s => F.safe i j k (s.trans h),
    F.sorted.sublist h, ?_⟩
  intro j hj
  have e := F.aligned j hj
  clear h F
  induction l generalizing n with
  | nil => simp [cols]
  | cons a as ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons,cols] at *
      split at e <;> simp_all

theorem sum_lower (w d : Nat) (l : List Nat) (h : ∀ x ∈ l, d ≤ bits w x) :
    l.length*d ≤ (l.map (bits w)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    specialize ih ht
    omega

theorem tail_ub {a b : List Nat} (F : Form 9 (a ++ b)) {d : Nat}
    (h : (a.map (bits 9)).sum < a.length*(d+1)) : ∀ y ∈ b, bits 9 y ≤ d := by
  intro y hy
  by_contra! high
  have hle := (List.pairwise_append.mp F.sorted).2.2
  exact (Nat.not_le_of_lt h) (sum_lower 9 _ a fun x hx =>
    high.trans_le (key_le_bits (F.domain y (by simp [hy])) (hle x hx y hy)))

private theorem uniform {l : List Nat} (F : Form 9 l) (len : l.length = 13)
    (tot : 78 ≤ (l.map (bits 9)).sum) : ∀ m ∈ l, bits 9 m = 6 := by
  have hi := run_sound runHigh (pref (n:=11) F) (by simp [len])
  let a := l.take 11
  let b := l.drop 11
  have eq : a ++ b = l := List.take_append_drop 11 l
  have la : a.length = 11 := by simp [a,len]
  have lb : b.length = 2 := by simp [b,len]
  change (a.map (bits 9)).sum < 67 at hi
  rw [← eq] at F tot ⊢
  rw [List.map_append,List.sum_append] at tot
  have ub := tail_ub F (d:=6) (by rw [la]; omega)
  have w := weight_le 9 6 b ub
  have hb : ∀ m ∈ b, bits 9 m = 6 := by
    intro m hm
    have := single_le 9 6 m b ub hm
    rw [lb] at this
    specialize ub m hm
    omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < b.length by omega)
  have lo : ∀ m ∈ a, 6 ≤ bits 9 m := by
    intro m hm
    rw [← hb y hy]
    exact key_le_bits (F.domain y (by simp [hy])) ((List.pairwise_append.mp F.sorted).2.2 m hm y hy)
  intro m hm
  rcases List.mem_append.mp hm with h|h
  · have lm := lo m h
    obtain ⟨u,v,e⟩ := List.mem_iff_append.mp h
    rw [e,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hi
    rw [e,List.length_append,List.length_cons] at la
    have lu := sum_lower 9 6 u fun z hz => lo z (by rw [e]; simp [hz])
    have lv := sum_lower 9 6 v fun z hz => lo z (by rw [e]; simp [hz])
    omega
  · exact hb m h

private theorem six_impossible {x y : Nat} {xs : List Nat}
    (F : Form 9 (x::y::xs)) (len : xs.length = 11)
    (unif : ∀ m ∈ x::y::xs, bits 9 m = 6) (small : y < 128) : False := by
  have ok : OK 9 (x::y::xs) 255 0 0 sixes := by
    refine ⟨fun m hm => List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr (F.domain m hm)),?_⟩,
      ?_,by simp,by simp⟩
    · exact beq_iff_eq.mpr (unif m hm)
    · intro j hj
      apply F.aligned
      by_contra! g
      have := Nat.testBit_lt_two_pow (show 255 < 2^j from
        Nat.lt_of_lt_of_le (by decide : 255 < 2^8) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp_all
  have hx := unif x (by simp)
  have hy := unif y (by simp)
  have lo : ∀ m ∈ y::xs, 6 ≤ bits 9 m := fun m h => (unif m (by simp [h])).ge
  obtain ⟨H,T⟩ := List.pairwise_cons.mp F.sorted
  obtain ⟨tie,next⟩ := advance ok F.safe H lo
  have passed := run6
  unfold start6 at passed
  have first := scan_pass passed (ok.1 x (by simp))
    (by change 78 ≤ 13 * bits 9 x; omega) tie
  have s : Safe 9 (y::xs) := fun i j k sub => F.safe i j k (sub.cons x)
  obtain ⟨H',T'⟩ := List.pairwise_cons.mp T
  obtain ⟨tie',next'⟩ := advance next s H' (fun m hm => lo m (by simp [hm]))
  unfold child at first
  dsimp only at first
  have second := scan_pass first (r := encodeRow 9 y)
    (List.mem_filter.mpr ⟨next.1 y (by simp), by
      change decide (key 9 y < 1664) = true
      simp only [key,hy,decide_eq_true_eq]; omega⟩)
    (by change 72 ≤ 12 * bits 9 y; omega) tie'
  have last := search_sound (fun m hm => F.domain m (by simp [hm]))
    (fun i j k sub => s i j k (sub.cons y)) T' next' (n:=66) (by rw [len]; exact second)
  have := sum_lower 9 6 xs (fun m hm => lo m (by simp [hm]))
  omega

/-- Thirteen missing triples give 39 pairs on just nine columns. -/
private theorem repeatPair (M : Square) (rs cs : List I) (lr : rs.length = 13)
    (lc : cs.length = 9) (degrees : ∀ i ∈ rs, (cs.filter (M i)).length = 6) :
    ∃ i j : I, [i,j].Sublist rs ∧ ∃ s : List I, s.Sublist cs ∧ s.length = 2 ∧
      (∀ c ∈ s, M i c = false) ∧ (∀ c ∈ s, M j c = false) := by
  let p := fun i s => List.all s (fun c => !(M i c))
  let qs := subsets cs 2
  have total := swapCount rs qs p
  have deg : ∀ i ∈ rs, (qs.filter (p i)).length = 3 := by
    intro i hi
    have lens := (List.filter_append_perm (M i) cs).length_eq
    rw [List.length_append, degrees i hi, lc] at lens
    have miss : (cs.filter fun c => !(M i c)).length = 3 := by omega
    unfold p qs
    rw [countCovered,miss]
    rfl
  have lhs : tot rs (fun i => (qs.filter (p i)).length) = 39 := by
    unfold tot
    rw [List.map_congr_left deg]
    simp [lr]
  have ex : ∃ s ∈ qs, 2 ≤ (rs.filter fun i => p i s).length := by
    by_contra! h
    have hh (l : List (List I)) (hl : l ⊆ qs) :
        tot l (fun s => (rs.filter fun i => p i s).length) ≤ l.length := by
      induction l with
      | nil => simp [tot]
      | cons s ss ih =>
        have := h s (hl (by simp))
        specialize ih (fun x hx => hl (by simp [hx]))
        simp only [tot,List.length_cons,List.map_cons,List.sum_cons] at *
        omega
    have hq := hh qs (fun _ h => h)
    have lq : qs.length = 36 := by unfold qs; rw [howMany,lc]; rfl
    rw [← total,lhs,lq] at hq; omega
  obtain ⟨s,hs,g⟩ := ex
  obtain ⟨st,ls⟩ := properties hs
  generalize eq : (rs.filter fun i => p i s) = l at g
  match l with
  | [] | [_] => simp at g
  | i::j::r =>
    have sub : (i::j::r).Sublist rs := eq ▸ List.filter_sublist
    have h (x : I) (hx : x ∈ i::j::r) : ∀ c ∈ s, M x c = false := by
      rw [← eq] at hx
      simpa [p,List.all_eq_true] using (List.mem_filter.mp hx).2
    exact ⟨i,j,(List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans sub,
      s,st,ls,h i (by simp),h j (by simp)⟩

theorem mask_zero_end (p : I → Bool) (a b : List I) (hb : ∀ c ∈ b, p c = false) :
    mask p (a ++ b) = mask p a := by
  have h : mask p b = 0 := by
    induction b with
    | nil => rfl
    | cons x xs ih => simp [mask,hb x (by simp),ih (fun z hz => hb z (by simp [hz]))]
  induction a with
  | nil => exact h
  | cons x xs ih => simp only [List.cons_append,mask,ih]

theorem movePair (M : Square) (cs s : List I) (i j : I)
    (lc : cs.length = 9) (st : s.Sublist cs) (ls : s.length = 2)
    (h : ∀ c ∈ s, M i c = false) (g : ∀ c ∈ s, M j c = false)
    (di : (cs.filter (M i)).length = 6) (dj : (cs.filter (M j)).length = 6) :
    ∃ c, c.Perm cs ∧ key c.length (mask (M i) c) ≤ 1599 ∧ key c.length (mask (M j) c) < 1664 := by
  obtain ⟨u,hu⟩ := st.exists_perm_append
  have len := hu.length_eq
  rw [List.length_append] at len
  let a := u.filter (M i)
  let b := u.filter fun c => !M i c
  have pu : (a ++ b).Perm u := List.filter_append_perm _ _
  have pc := (pu.append_right s).trans ((List.perm_append_comm).trans hu.symm)
  have la : a.length = 6 := by
    have d := (hu.filter (M i)).length_eq
    rw [di,List.filter_append,List.filter_eq_nil_iff.mpr (fun c hc => by simp [h c hc]),List.nil_append] at d
    exact d.symm
  refine ⟨_,pc,?_,?_⟩
  · unfold key
    rw [count,(pc.filter _).length_eq,di,pc.length_eq,lc,mask_zero_end _ _ _ h,
      mask_zero_end _ _ _ (show ∀ z ∈ b, M i z = false from
        fun z hz => by simpa using (List.mem_filter.mp hz).2)]
    have := fits (M i) a
    rw [la] at this
    omega
  · unfold key
    rw [count,(pc.filter _).length_eq,dj,pc.length_eq,lc,mask_zero_end _ _ _ g]
    have := fits (M j) (a ++ b)
    rw [pu.length_eq,show u.length = 7 by omega] at this
    omega

theorem no78 (M : Square) (rs cs : List I) (lc : cs.length = 9)
    (can : Canon M rs cs) (lr : rs.length = 17)
    (F : Form 9 (encode M rs cs)) :
    ((encode M rs cs).map (bits 9)).sum ≤ 97 := by
  let l := encode M rs cs
  have len : l.length = 17 := by simp [l,encode,lr]
  have lt : ((l.take 13).map (bits 9)).sum < 78 := by
    by_contra! high
    have u := uniform (pref F) (by simp [l,len]) high
    have d : ∀ i ∈ rs.take 13, (cs.filter (M i)).length = 6 := by
      intro i hi
      rw [← count,lc]
      apply u
      rw [encode,← List.map_take]
      exact List.mem_map_of_mem hi
    obtain ⟨i,j,sub,s,st,ls,h,g⟩ := repeatPair M _ cs (by simp [lr]) lc d
    obtain ⟨c,pc,ki,kj⟩ := movePair M cs s i j lc st ls h g
      (d i (sub.subset (by simp))) (d j (sub.subset (by simp)))
    obtain ⟨t,pt⟩ := (sub.trans (List.take_sublist _ _)).exists_perm_append
    have best := can (i::j::t) c pt.symm pc
    have keq : keys M rs cs = l.map (key cs.length) := by simp [keys,l,encode,Function.comp_def]
    rw [keq] at best
    change ¬Less (key c.length (mask (M i) c) :: key c.length (mask (M j) c) :: keys M t c)
      (l.map (key cs.length)) at best
    rw [lc] at best
    have ff := pref (n:=13) F
    change Form 9 (l.take 13) at ff
    change ∀ m ∈ l.take 13, bits 9 m = 6 at u
    generalize el : l = z at len best ff u
    match z with
    | [] | [_] => simp at len
    | x::y::xs =>
      simp only [List.take_succ_cons] at u ff
      simp only [List.map_cons] at best
      have hx := u x (by simp)
      have hy := u y (by simp)
      have lower : 63 ≤ x := by
        by_contra! sm
        have h63 : ∀ b : Fin 63, bits 9 b.val < 6 := by decide +kernel
        have : bits 9 x < 6 := h63 ⟨x,sm⟩
        omega
      have sm : y < 128 := by
        by_contra! hy'
        apply best
        have hle : key c.length (mask (M i) c) ≤ key 9 x := by unfold key at ki ⊢; rw [hx]; omega
        rcases Nat.lt_or_eq_of_le hle with low|same
        · exact List.Lex.rel low
        rw [same]
        apply List.Lex.cons
        apply List.Lex.rel
        unfold key at kj ⊢; rw [hy]; omega
      exact six_impossible ff (by simp at len; simp [len]) u sm
  let a := l.take 13
  let b := l.drop 13
  have eq : a ++ b = l := List.take_append_drop 13 l
  have la : a.length = 13 := by simp [a,len]
  have lb : b.length = 4 := by simp [b,len]
  change Form 9 l at F
  rw [← eq] at F
  change (a.map (bits 9)).sum < 78 at lt
  have ub := tail_ub F (d:=5) (by rw [la];omega)
  have h := weight_le 9 5 b ub
  change (l.map (bits 9)).sum ≤ 97
  rw [← eq,List.map_append,List.sum_append]
  omega

theorem width9 (M : Square) (free : Free M) (a : I) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (len : cs.length = 9) :
    (cs.map (deg (tr M))).sum ≤ 106 := by
  obtain ⟨r,c,pc,can,_,rfl,F,L,S⟩ := getForm M free a cs hc hit
  rw [len] at F S
  have lr : r.length = 17 := by simpa [encode] using L
  have := no78 M r c (pc.length_eq.trans len) can lr F
  omega

end Z18Eq196.Quad
end LeapsInBounds.Proofs.Zarankiewicz18
