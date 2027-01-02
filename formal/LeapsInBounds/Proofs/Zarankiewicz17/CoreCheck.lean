import LeapsInBounds.Proofs.Zarankiewicz17.Fast
import LeapsInBounds.Proofs.Zarankiewicz17.Cap

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! The check of a complete core with masks over `subs 16 t`, picks, `cq` and `cq2`. -/
namespace Karp
open Z17 Z17Core Z17Core.Rect

noncomputable def place (gt : Nat → Nat) (q W2 J : Nat) : Nat := zn (hits q W2 J) 0 (Nat.succ (gt (hits q W2 J)))

/-- An entry `e` of `plan` has `j = e % 8` picks and mode `m = e / 8`:
`m = 0` uses `cq` with `ext`, `m = 1` uses `cq` with `ext2`, `m ≥ 2` uses `cq2`. -/
noncomputable def core (n ft gt Y : Nat → Nat) (N1 : List Nat) (o1 : Nat) (N3 : List Nat) (o3 : Nat) (N2 : List Nat) (o2 full all q2 q3 : Nat)
    (plan : List Nat) (room : Nat) (a : List Nat) : Bool :=
  force (tag (vp N2 o2 a)) fun W2 =>
    force (Nat.xor (uzF n all ft N1 o1 N3 o3 full a) (Nat.mod W2 2305843009213693951)) fun U =>
    cond (pk n W2 (fun G => Nat.sub G 1) Y (place gt q2 W2) (fun U => Nat.blt U 18446744073709551616) room U) true
      (force (tag (vp N3 o3 a)) fun V => List.rec (motive := fun _ => Bool) false (fun e _ r =>
        cond (cond (Nat.ble (Nat.mod e 8) room) (force (Nat.sub room (Nat.mod e 8)) fun c =>
          pk n W2 (fun G => Nat.sub G 1) Y (place gt q2 W2) (fun U => mem Y (fun l =>
            isZero (Nat.div e 8) (cq q2 W2 (ext q3 V) 700 l c)
              (isZero (Nat.sub (Nat.div e 8) 1) (cq q2 W2 (ext2 q3 V) 700 l c) (cq2 q2 W2 q3 V 700 l c))) 700 U List.nil) (Nat.mod e 8) U) false) true r) plan)

theorem keeps_xor {t U s y : Nat} (hs : s < 2^64) (h : Keeps t U y) : Keeps t (Nat.xor U s) y := by
  intro i hi sub
  have a := h i hi sub
  show (U ^^^ s).testBit (i+64) = true
  rw [Nat.testBit_xor, a, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl

theorem core_sound {t : Nat} {n ft gt Y : Nat → Nat} {N1 : List Nat} {o1 k full all o3 o2 q2 q3 room : Nat} {plan l3 l2 N3 N2 : List Nat}
    (ht : 1 ≤ t)
    (hn : ∀ r < 16, ∀ i (h : i < (subs 16 t).length), (n r).testBit (i+64) = (subs 16 t)[i].testBit r)
    (hY : ∀ i (h : i < (subs 16 t).length), Y (2^(i+65) - 2^64) = (subs 16 t)[i])
    (hf : ∀ i < (subs 16 t).length, full.testBit (i+64) = true)
    (ha : ∀ i < (subs 16 t).length, all.testBit (i+64) = true)
    (e3 : N3 = (List.range k).map (avoid 32 l3)) (e3' : o3 = pack 32 (l3.map fun _ => 1))
    (e2 : N2 = (List.range k).map (avoid 32 l2)) (e2' : o2 = pack 32 (l2.map fun _ => 1))
    (c3 : ∀ T ∈ l3, ((List.range k).filter fun j => T.testBit j).length = 3)
    (c2 : ∀ T ∈ l2, ((List.range k).filter fun j => T.testBit j).length = 2)
    {M : Square} (free : Free M) {rs cs os : List I} (lr : rs.length = 16) (nr : rs.Nodup) (hk : cs.length = k)
    (nc : (cs ++ os).Nodup)
    (h : core n ft gt Y N1 o1 N3 o3 N2 o2 full all q2 q3 plan room (encode M rs cs) = true) :
    (os.map fun o => (rs.filter fun i => M i o).length).sum ≤ os.length * (t - 1) + room := by
  subst e3 e3' e2 e2'
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp nc
  have nr' : rs.reverse.Nodup := List.nodup_reverse.mpr nr
  have la : (encode M rs cs).length = 16 := by simp [encode, lr]
  have lrr : rs.reverse.length = 16 := by simp [lr]
  let y : I → Nat := fun o => mask (fun i => M i o) rs.reverse
  have yb : ∀ o r, r < 16 → (y o).testBit r = M (rs.reverse.getD r 0) o := fun o r hr => mask_bit _ 0 _ _ (by omega)
  have fam : ∀ z ∈ os.map y, z < 2^16 ∧ Clean (vp ((List.range k).map (avoid 32 l3)) (pack 32 (l3.map fun _ => 1)) (encode M rs cs)) z ∧
      Keeps t (uzF n all ft N1 o1 ((List.range k).map (avoid 32 l3)) (pack 32 (l3.map fun _ => 1)) full (encode M rs cs)) z := by
    intro z hz
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
    have quad3 : ∀ T ∈ l3, ∀ r1 r2 r3 r4 : Nat, r2 < r1 → r3 < r2 → r4 < r3 → r1 < 16 →
        (∀ r ∈ [r1,r2,r3,r4], (y o).testBit r = true ∧ ∀ j < k, T.testBit j = true → (rowAt (encode M rs cs) r).testBit j = true) → False := by
      intro T hT r1 r2 r3 r4 a1 a2 a3 a4 hh
      have oc : o ∉ colsOf k cs T := fun m => n3 o (colsOf_mem hk o m) o ho rfl
      refine k44 free nr' a1 a2 a3 (by omega) (C := o :: colsOf k cs T) (List.nodup_cons.mpr ⟨oc, colsOf_nodup n1 hk T⟩)
        (by rw [List.length_cons, colsOf, List.length_map, c3 T hT]) ?_
      intro r hr j hj
      obtain ⟨b1, b2⟩ := hh r hr
      have lt : r < 16 := by simp at hr; omega
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [← yb _ r lt]; exact b1
      · exact colsOf_hit hk (by omega) b2 j hj
    refine ⟨by have := fits (fun i => M i o) rs.reverse; rwa [lrr] at this, ?_, ?_⟩
    · rintro ⟨t', r1, r2, r3, r4, a1, a2, a3, ⟨b1, b2, b3, b4⟩, c⟩
      obtain ⟨T1, m1, e1, l1, t1⟩ := vp_field' (by omega) (by omega) b1
      obtain ⟨T2, m2, e2, l2, t2⟩ := vp_field' (by omega) (by omega) b2
      obtain ⟨T3, m3, e3, l3, t3⟩ := vp_field' (by omega) (by omega) b3
      obtain ⟨T4, m4, e4, l4, t4⟩ := vp_field' (by omega) (by omega) b4
      rw [e1] at e2 e3 e4
      obtain rfl := Option.some.inj e2; obtain rfl := Option.some.inj e3; obtain rfl := Option.some.inj e4
      refine quad3 T1 m1 r1 r2 r3 r4 a1 a2 a3 (by omega) ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨c.1, t1⟩
      · exact ⟨c.2.1, t2⟩
      · exact ⟨c.2.2.1, t3⟩
      · exact ⟨c.2.2.2, t4⟩
    · intro i hi sub
      apply uzF_bit (by omega) (hf i hi) (ha i hi) (fun r hr => hn r hr i hi) _ (by omega)
      rintro ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, a4, hh⟩
      exact quad3 T hT r1 r2 r3 r4 a1 a2 a3 (by omega) fun r hr => ⟨sub r (hh r hr).1, (hh r hr).2⟩
  have far : (os.map y).Pairwise (Far (vp ((List.range k).map (avoid 32 l2)) (pack 32 (l2.map fun _ => 1)) (encode M rs cs))) := by
    rw [List.pairwise_map]
    refine (List.Pairwise.imp_of_mem ?_ n2)
    rintro o o' ho ho' ne ⟨t', r1, r2, r3, r4, a1, a2, a3, ⟨b1, b2, b3, b4⟩, c, c'⟩
    obtain ⟨T1, m1, e1, l1, t1⟩ := vp_field' (by omega) (by omega) b1
    obtain ⟨T2, m2, e2, l2, t2⟩ := vp_field' (by omega) (by omega) b2
    obtain ⟨T3, m3, e3, l3, t3⟩ := vp_field' (by omega) (by omega) b3
    obtain ⟨T4, m4, e4, l4, t4⟩ := vp_field' (by omega) (by omega) b4
    rw [e1] at e2 e3 e4
    obtain rfl := Option.some.inj e2; obtain rfl := Option.some.inj e3; obtain rfl := Option.some.inj e4
    have oc : ∀ o ∈ os, o ∉ colsOf k cs T1 := fun o ho m => n3 o (colsOf_mem hk o m) o ho rfl
    refine k44 free nr' a1 a2 a3 (by omega) (C := o :: o' :: colsOf k cs T1)
      (List.nodup_cons.mpr ⟨by simp only [List.mem_cons, not_or]; exact ⟨ne, oc o ho⟩, List.nodup_cons.mpr ⟨oc o' ho', colsOf_nodup n1 hk T1⟩⟩)
      (by rw [List.length_cons, List.length_cons, colsOf, List.length_map, c2 T1 m1]) ?_
    intro r hr j hj
    have hit : r < 16 ∧ (y o).testBit r = true ∧ (y o').testBit r = true ∧
        ∀ j < k, T1.testBit j = true → (rowAt (encode M rs cs) r).testBit j = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨by omega, c.1, c'.1, t1⟩
      · exact ⟨by omega, c.2.1, c'.2.1, t2⟩
      · exact ⟨by omega, c.2.2.1, c'.2.2.1, t3⟩
      · exact ⟨by omega, c.2.2.2, c'.2.2.2, t4⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [← yb _ r hit.1]; exact hit.2.1
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [← yb _ r hit.1]; exact hit.2.2.1
    · exact colsOf_hit hk (by omega) hit.2.2.2 j hj
  have hW : ∀ t' r, (fld 32 (vp ((List.range k).map (avoid 32 l2)) (pack 32 (l2.map fun _ => 1)) (encode M rs cs)) t').testBit r = true → r < 16 := by
    intro t' r hr; obtain ⟨_, _, l, _⟩ := vp_field (by omega) (by omega) hr; omega
  have f : ((os.map y).map card).sum ≤ (os.map y).length * (t - 1) + room := by
    unfold core at h; simp only [force_eq] at h
    generalize uzF n all ft N1 o1 _ _ full (encode M rs cs) = U at h fam
    generalize vp _ (pack 32 (l2.map fun _ => 1)) (encode M rs cs) = A2 at h far hW
    generalize vp _ (pack 32 (l3.map fun _ => 1)) (encode M rs cs) = A3 at h fam
    replace fam := fun z hz => (⟨(fam z hz).1, (fam z hz).2.1, keeps_xor (s := Nat.mod (tag A2) 2305843009213693951)
      (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)) (fam z hz).2.2⟩ : _ ∧ _ ∧ _)
    generalize Nat.xor U (Nat.mod (tag A2) 2305843009213693951) = U at h fam
    cases first : pk n (tag A2) (fun G => Nat.sub G 1) Y (place gt q2 (tag A2)) (fun U => Nat.blt U 18446744073709551616) room U with
    | true =>
      have := pk_sound (t := t) (c := 0) ht hn hW (fun U ys h hy _ => few (fun y m =>
        card_le ht (hy y m).2.2 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h) (by decide))) 0) room U _ first fam far
      omega
    | false =>
      rw [first, Bool.cond_false] at h
      induction plan with
      | nil => simp at h
      | cons e plan ih =>
        let chk : List Nat → Nat → Bool := fun l c =>
          isZero (Nat.div e 8) (cq q2 (tag A2) (ext q3 (tag A3)) 700 l c)
            (isZero (Nat.sub (Nat.div e 8) 1) (cq q2 (tag A2) (ext2 q3 (tag A3)) 700 l c) (cq2 q2 (tag A2) q3 (tag A3) 700 l c))
        have hchk : ∀ l c (ys : List Nat), chk l c = true →
            (∀ y ∈ ys, y < 2^16 ∧ Clean A3 y ∧ Cover t l y) → ys.Pairwise (Far A2) → (ys.map card).sum ≤ ys.length * (t - 1) + c := by
          intro l c ys hc hy far'
          dsimp [chk] at hc
          rw [isZero_eq] at hc; split at hc
          · exact cq_sound ht (ext_ge ht) 700 l c ys hc hy far'
          · rw [isZero_eq] at hc; split at hc
            · exact cq_sound ht (ext2_ge ht) 700 l c ys hc hy far'
            · exact cq2_sound ht 700 l c ys hc hy far'
        let tst : Nat → Bool := fun e => cond (Nat.ble (e%8) room) (pk n (tag A2) (fun G => Nat.sub G 1) Y (place gt q2 (tag A2)) (fun U => mem Y (fun l =>
          isZero (Nat.div e 8) (cq q2 (tag A2) (ext q3 (tag A3)) 700 l (Nat.sub room (e%8)))
            (isZero (Nat.sub (Nat.div e 8) 1) (cq q2 (tag A2) (ext2 q3 (tag A3)) 700 l (Nat.sub room (e%8))) (cq2 q2 (tag A2) q3 (tag A3) 700 l (Nat.sub room (e%8))))) 700 U []) (e%8) U) false
        have h : cond (tst e) true (List.rec (motive := fun _ => Bool) false (fun e _ r => cond (tst e) true r) plan) = true := h
        cases g : tst e with
        | false => rw [g, Bool.cond_false] at h; exact ih h
        | true =>
          obtain ⟨g1, g2⟩ := cond_and (show cond (Nat.ble (e%8) room) _ false = true from g)
          have g1 := Nat.le_of_ble_eq_true g1
          have := pk_sound (t := t) (c := room - e%8) ht hn hW (fun U ys h hy far => mem_sound (t := t) (ys := ys) hY
            (fun l hl cov => hchk l (room - e%8) ys hl (fun y m => ⟨(hy y m).1, (hy y m).2.1, cov y m⟩) far) 700 U [] h
            fun y m i hi sub => Or.inl ((hy y m).2.2 i hi sub)) (e%8) U _ g2 fam far
          omega
  have e : (os.map y).map card = os.map fun o => (rs.filter fun i => M i o).length := by
    rw [List.map_map]; apply List.map_congr_left; intro o _
    have := card_mask (fun i => M i o) rs.reverse
    rw [lrr] at this
    show card (y o) = _
    unfold card; rw [this, List.filter_reverse, List.length_reverse]
  rw [e, List.length_map] at f
  exact f

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
