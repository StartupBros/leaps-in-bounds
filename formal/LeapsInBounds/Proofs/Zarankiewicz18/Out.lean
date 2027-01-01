import LeapsInBounds.Proofs.Zarankiewicz18.Heavy
import LeapsInBounds.Proofs.Zarankiewicz18.Leaf

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! A complete core leaves too little room outside. Matrix-level argument and the cap theorem. -/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

/-! ### the check on a complete core -/

noncomputable def thr (sg : Nat → Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x a r => Nat.lor r (Nat.land (twOf sg a) (sg x)))

/-- `ft` guesses a field from `E ^^^ (E-1)`, where `E` has bits at multiples of `w`. -/
noncomputable def each (n : Nat → Nat) (w V : Nat) (ft : Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ U => U)
    (fun _ ih E U => isZero E U (force (ft (Nat.xor E (Nat.sub E 1))) fun t => force (kill n U (fld w V t)) fun U =>
      force (Nat.land E (Nat.sub E 1)) fun E => ih E U))

/-- Row sets with no four rows that share three core columns. Set `i` is bit `i+64`. The low
64 bits carry a salt. `N1`, `o1` only suggest which column sets to look at. -/
noncomputable def uz (n : Nat → Nat) (w : Nat) (ft : Nat → Nat) (N1 : List Nat) (o1 : Nat) (N : List Nat) (o full : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) full (fun x a r => force x fun x =>
    force (Nat.land (thr (fun x => sigA N1 x o1) a) (sigA N1 x o1)) fun E =>
    force (vp N o (x::a)) fun V => force (Nat.xor r (Nat.mod V 2305843009213693951)) fun U => each n w V ft 200 E U)

/-- Choose a place `t` and a row set `I`; any choice is sound. `Y` guesses the row set of the
lowest element of `U`, and `gt` a place from the flags `G`. -/
noncomputable def choose (gt Y test : Nat → Nat) (f : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun _ I G => isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I))
    (fun _ ih U I G => cond (Nat.blt U (Nat.pow 2 64)) (isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I))
      (force (Nat.sub U (Nat.pow 2 64)) fun p => force (Nat.land I (Y (Nat.xor U p))) fun J => force (Nat.land U p) fun U =>
        force (test J) fun g => isZero g (ih U I G) (ih U J g)))

theorem choose_some {gt Y test : Nat → Nat} {f : Nat → Nat → Bool} : ∀ k U I G,
    choose gt Y test f k U I G = true → ∃ t J, f t J = true := by
  intro k
  have fini : ∀ I G, isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I) = true →
      ∃ t J, f t J = true := by
    intro I G h; rw [isZero_eq, force_eq] at h; split at h <;> exact ⟨_, _, h⟩
  induction k with
  | zero => intro U I G h; exact fini I G h
  | succ k ih =>
    intro U I G h
    have h : cond (Nat.blt U (Nat.pow 2 64)) (isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I))
      (force (Nat.sub U (Nat.pow 2 64)) fun p => force (Nat.land I (Y (Nat.xor U p))) fun J => force (Nat.land U p) fun U =>
        force (test J) fun g => isZero g (choose gt Y test f k U I G) (choose gt Y test f k U J g)) = true := h
    cases q : Nat.blt U (Nat.pow 2 64) with
    | true => rw [q] at h; exact fini I G h
    | false =>
      rw [q, Bool.cond_false] at h
      simp only [force_eq, isZero_eq] at h; split at h <;> exact ih _ _ _ h

/-- Empty `U` by at most `k` removals of four-sets that only one outside column can contain. -/
noncomputable def fin (n : Nat → Nat) (w W2 : Nat) (gt Y : Nat → Nat) (test : Nat → Nat → Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun U => Nat.blt U (Nat.pow 2 64))
    (fun _ ih U => force U fun U => cond (Nat.blt U (Nat.pow 2 64)) true (force (Nat.sub U (Nat.pow 2 64)) fun p => force (Nat.land U p) fun U' =>
      force (Y (Nat.xor U p)) fun I => choose gt Y (test W2) (fun t I => force (Nat.land (fld w W2 t) I) fun V =>
        top V false fun r1 V => top V false fun r2 V => top V false fun r3 V => top V false fun r4 _ =>
          ih (quad n U r4 r3 r2 r1)) 5 U' I 0))

noncomputable def leaf (n : Nat → Nat) (w : Nat) (ft gt : Nat → Nat) (N1 : List Nat) (o1 : Nat) (N3 : List Nat) (o3 : Nat) (N2 : List Nat) (o2 full : Nat)
    (Y : Nat → Nat) (test : Nat → Nat → Nat) (W need dmax d : Nat) (a : List Nat) : Bool :=
  cond (Nat.ble (71 + need + d + dmax) W)
    (force (vp N2 o2 a) fun W2 => fin n w W2 gt Y test (Nat.sub W (71 + need + d + dmax)) (uz n w ft N1 o1 N3 o3 full a)) false

/-! ### soundness -/

def card (y : Nat) : Nat := ((List.range 17).filter fun r => y.testBit r).length

/-- No four rows of a common field lie in both sets. -/
def Apart (w W2 y y' : Nat) : Prop := ¬ ∃ t r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
  ((fld w W2 t).testBit r1 = true ∧ (fld w W2 t).testBit r2 = true ∧ (fld w W2 t).testBit r3 = true ∧ (fld w W2 t).testBit r4 = true) ∧
  (y.testBit r1 = true ∧ y.testBit r2 = true ∧ y.testBit r3 = true ∧ y.testBit r4 = true) ∧
  (y'.testBit r1 = true ∧ y'.testBit r2 = true ∧ y'.testBit r3 = true ∧ y'.testBit r4 = true)

def Keeps (U y : Nat) : Prop := ∀ i (h : i < (subs 17 11).length),
  (∀ r, (subs 17 11)[i].testBit r = true → y.testBit r = true) → U.testBit (i+64) = true

theorem card_le {U y : Nat} (k : Keeps U y) (z : U < 2^64) : card y ≤ 10 := by
  apply Nat.le_of_not_lt; intro lt
  obtain ⟨s, hs, c⟩ := subs_cover 17 11 y lt
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hs
  have := k i hi fun r hr => (c r (by rw [e] at hr; exact hr)).2
  have := Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit this) z
  have := (Nat.pow_lt_pow_iff_right (by omega)).mp this
  omega

def drop (y r : Nat) : Nat := y ^^^ 2^r
theorem drop_bit {y r s : Nat} (h : y.testBit r = true) : (drop y r).testBit s = (y.testBit s && decide (s ≠ r)) := by
  unfold drop; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : r = s
  · subst e; simp [h]
  · simp [e, Ne.symm e]

theorem card_drop {y r : Nat} (h : y.testBit r = true) : card y ≤ card (drop y r) + 1 := by
  unfold card
  have aux : ∀ l : List Nat, l.Nodup → (l.filter fun s => y.testBit s).length ≤ (l.filter fun s => (drop y r).testBit s).length + 1 ∧
      (r ∉ l → (l.filter fun s => y.testBit s).length = (l.filter fun s => (drop y r).testBit s).length) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s l ih =>
      intro nd
      obtain ⟨n1, n2⟩ := List.nodup_cons.mp nd
      obtain ⟨a, b⟩ := ih n2
      by_cases e : s = r
      · subst e
        have b := b n1
        refine ⟨?_, fun h => (h (by simp)).elim⟩
        have : (drop y s).testBit s = false := by rw [drop_bit h]; simp
        simp only [List.filter_cons, h, this, if_true, List.length_cons]; simp; omega
      · have : (drop y r).testBit s = y.testBit s := by rw [drop_bit h]; simp [e]
        simp only [List.filter_cons, this]
        cases y.testBit s
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨a, fun h => b fun m => h (by simp [m])⟩
        · simp only [if_true, List.length_cons]
          exact ⟨by omega, fun h => by rw [b fun m => h (by simp [m])]⟩
  exact (aux _ List.nodup_range).1

theorem fin_sound {n : Nat → Nat} {w W2 : Nat} {gt Y : Nat → Nat} {test : Nat → Nat → Nat}
    (hn : ∀ r < 17, ∀ i (h : i < (subs 17 11).length), (n r).testBit (i+64) = (subs 17 11)[i].testBit r)
    (hW : ∀ t r, (fld w W2 t).testBit r = true → r < 17) :
    ∀ k U (ys : List Nat), fin n w W2 gt Y test k U = true → (∀ y ∈ ys, y < 2^17 ∧ Keeps U y) → ys.Pairwise (Apart w W2) →
      (ys.map card).sum ≤ ys.length * 10 + k := by
  have base : ∀ U (ys : List Nat) k, U < 2^64 → (∀ y ∈ ys, y < 2^17 ∧ Keeps U y) → (ys.map card).sum ≤ ys.length * 10 + k := by
    intro U ys k z h
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have a := ih fun y hy => h y (by simp [hy])
      have b := card_le (h y (by simp)).2 z
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  intro k
  induction k with
  | zero =>
    intro U ys h hy _
    exact base U ys 0 (Nat.le_of_ble_eq_true h) hy
  | succ k ih =>
    intro U ys h hy ap
    have h : force U (fun U => cond (Nat.blt U (Nat.pow 2 64)) true (force (Nat.sub U (Nat.pow 2 64)) fun p => force (Nat.land U p) fun U' =>
      force (Y (Nat.xor U p)) fun I => choose gt Y (test W2) (fun t I => force (Nat.land (fld w W2 t) I) fun V =>
        top V false fun r1 V => top V false fun r2 V => top V false fun r3 V => top V false fun r4 _ =>
          fin n w W2 gt Y test k (quad n U r4 r3 r2 r1)) 5 U' I 0)) = true := h
    rw [force_eq] at h
    cases z : Nat.blt U (Nat.pow 2 64) with
    | true => exact base U ys (k+1) (Nat.le_of_ble_eq_true z) hy
    | false =>
      rw [z, Bool.cond_false] at h
      simp only [force_eq] at h
      obtain ⟨t, J, h⟩ := choose_some _ _ _ _ h
      obtain ⟨r1, r2, r3, r4, l1, l2, l3, hv, h⟩ : ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
          ((fld w W2 t).testBit r1 = true ∧ (fld w W2 t).testBit r2 = true ∧ (fld w W2 t).testBit r3 = true ∧ (fld w W2 t).testBit r4 = true) ∧
          fin n w W2 gt Y test k (quad n U r1 r2 r3 r4) = true := by
        have lV : Nat.land (fld w W2 t) J < 2^17 := by
          refine Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_pow_two_of_testBit _ fun r hr => ?_)
          cases e : (fld w W2 t).testBit r with
          | false => rfl
          | true => have := hW t r e; omega
        rcases top_cases (Nat.land (fld w W2 t) J) false _ lV with q | ⟨r1, V1, q, l1, h1, g1⟩ <;> rw [q] at h
        · simp at h
        rcases top_cases V1 false _ l1 with q | ⟨r2, V2, q, l2, h2, g2⟩ <;> rw [q] at h
        · simp at h
        rcases top_cases V2 false _ l2 with q | ⟨r3, V3, q, l3, h3, g3⟩ <;> rw [q] at h
        · simp at h
        rcases top_cases V3 false _ l3 with q | ⟨r4, V4, q, _, h4, g4⟩ <;> rw [q] at h
        · simp at h
        have a2 := g1 _ h2; have b2 := g2 _ h3; have c2 := g3 _ h4
        have pr : ∀ r, (Nat.land (fld w W2 t) J).testBit r = true → (fld w W2 t).testBit r = true := by
          intro r hr
          have hr : ((fld w W2 t) &&& J).testBit r = true := hr
          rw [Nat.testBit_and, Bool.and_eq_true] at hr; exact hr.1
        exact ⟨r4, r3, r2, r1, c2.1, b2.1, a2.1, ⟨pr _ (g1 _ (g2 _ c2.2).2).2, pr _ (g1 _ b2.2).2, pr _ a2.2, pr _ h1⟩, h⟩
      let has4 : Nat → Prop := fun y => y.testBit r1 = true ∧ y.testBit r2 = true ∧ y.testBit r3 = true ∧ y.testBit r4 = true
      have keep : ∀ y, y < 2^17 → Keeps U y → ¬ has4 y → Keeps (quad n U r1 r2 r3 r4) y := by
        intro y yl hk no i hi sub
        apply quad_bit n (hk i hi sub)
        intro hh
        have lt : ∀ r, (n r).testBit (i+64) = true → r < 17 → y.testBit r = true := by
          intro r hr lt; rw [hn r lt i hi] at hr; exact sub r hr
        have b := hW t r1 hv.1
        exact no ⟨lt _ hh.1 b, lt _ hh.2.1 (by omega), lt _ hh.2.2.1 (by omega), lt _ hh.2.2.2 (by omega)⟩
      have symm : ∀ {y y'}, Apart w W2 y y' → Apart w W2 y' y := by
        rintro y y' h ⟨t, r1, r2, r3, r4, a, b, c, d, e, f⟩; exact h ⟨t, r1, r2, r3, r4, a, b, c, d, f, e⟩
      by_cases ex : ∃ y ∈ ys, has4 y
      · obtain ⟨y, my, hy4⟩ := ex
        obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp my
        have ap' := List.pairwise_cons.mp ((List.pairwise_middle symm).mp ap)
        have oth : ∀ z ∈ u ++ v, ¬ has4 z := fun z hz h4 => ap'.1 z hz ⟨t, r1, r2, r3, r4, l1, l2, l3, hv, hy4, h4⟩
        have sb : ∀ s, (drop y r1).testBit s = true → y.testBit s = true := by
          intro s hs; rw [drop_bit hy4.1, Bool.and_eq_true] at hs; exact hs.1
        have yl := (hy y my)
        have dl : drop y r1 < 2^17 := by
          apply Nat.lt_pow_two_of_testBit; intro s hs
          cases e : (drop y r1).testBit s with
          | false => rfl
          | true => have := sb s e; rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le yl.1 (Nat.pow_le_pow_right (by omega) hs))] at this; simp at this
        have r := ih (quad n U r1 r2 r3 r4) (u ++ drop y r1 :: v) h (by
            intro z hz
            rcases List.mem_append.mp hz with hz | hz
            · have m := hy z (by simp [hz]); exact ⟨m.1, keep z m.1 m.2 (oth z (by simp [hz]))⟩
            · rcases List.mem_cons.mp hz with rfl | hz
              · refine ⟨dl, keep _ dl (fun i hi sub => yl.2 i hi fun r hr => sb r (sub r hr)) ?_⟩
                intro h4; have := h4.1; rw [drop_bit hy4.1] at this; simp at this
              · have m := hy z (by simp [hz]); exact ⟨m.1, keep z m.1 m.2 (oth z (by simp [hz]))⟩)
          ((List.pairwise_middle symm).mpr (List.pairwise_cons.mpr ⟨by
            intro z hz ⟨t, r1, r2, r3, r4, a, b, c, d, e, f⟩
            exact ap'.1 z hz ⟨t, r1, r2, r3, r4, a, b, c, d, ⟨sb _ e.1, sb _ e.2.1, sb _ e.2.2.1, sb _ e.2.2.2⟩, f⟩, ap'.2⟩))
        have c := card_drop hy4.1
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at r ⊢
        omega
      · have r := ih (quad n U r1 r2 r3 r4) ys h (fun z hz => ⟨(hy z hz).1, keep z (hy z hz).1 (hy z hz).2 fun h4 => ex ⟨z, hz, h4⟩⟩) ap
        omega

theorem mask_bit (p : I → Bool) (d : I) (cs : List I) (s : Nat) (h : s < cs.length) :
    (mask p cs).testBit s = p (cs.getD s d) := by
  induction cs generalizing s with
  | nil => simp at h
  | cons c cs ih =>
    cases s with
    | zero => rw [Nat.testBit_zero]; cases e : p c <;> simp [mask, e]
    | succ s =>
      have : mask p (c::cs) / 2 = mask p cs := by simp only [mask]; split <;> omega
      rw [Nat.testBit_succ, this, ih s (by simpa using h)]; simp

theorem uz_bit {n ft : Nat → Nat} {w k full i o1 : Nat} {N1 : List Nat} (hi : 64 ≤ i) {l : List Nat} {y : Nat} (hw : 17 ≤ w)
    (hf : full.testBit i = true) (hy : ∀ r < 17, (n r).testBit i = y.testBit r) :
    ∀ a : List Nat, a.length ≤ 17 →
      (¬ ∃ T ∈ l, ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧ r1 < a.length ∧
        (∀ r ∈ [r1,r2,r3,r4], y.testBit r = true ∧ ∀ j < k, T.testBit j = true → (rowAt a r).testBit j = true)) →
      (uz n w ft N1 o1 ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) full a).testBit i = true := by
  intro a
  induction a with
  | nil => intro _ _; exact hf
  | cons x a ih =>
    intro len no
    have len' : a.length + 1 ≤ 17 := by simpa using len
    have prev := ih (by omega) (by
      rintro ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, a4, h⟩
      refine no ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, by simp; omega, ?_⟩
      intro r hr
      have lt : r < a.length := by simp at hr; omega
      rw [rowAt_cons x a r lt]; exact h r hr)
    have go : ∀ f E U, U.testBit i = true → (each n w (vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) (x::a)) ft f E U).testBit i = true := by
      intro f
      induction f with
      | zero => intro E U h; exact h
      | succ f ih =>
        intro E U h
        show (isZero E U (force (ft (Nat.xor E (Nat.sub E 1))) fun t => force (kill n U (fld w (vp _ _ (x::a)) t)) fun U =>
          force (Nat.land E (Nat.sub E 1)) fun E => each n w _ ft f E U)).testBit i = true
        rw [isZero_eq]; split
        · exact h
        · simp only [force_eq]
          generalize ft (Nat.xor E (Nat.sub E 1)) = c
          -- all four rows come from the same field, so from the same column set
          have same : ∀ r, (fld w (vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) (x::a)) c).testBit r = true →
              ∃ T ∈ l, l[c]? = some T ∧ r < (x::a).length ∧ ∀ j < k, T.testBit j = true → (rowAt (x::a) r).testBit j = true :=
            fun r hr => vp_field' (by omega) (by simp; omega) hr
          have lV : fld w (vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) (x::a)) c < 2^17 := by
            refine Nat.lt_pow_two_of_testBit _ fun r hr => ?_
            cases e : (fld w (vp ((List.range k).map (avoid w l)) (pack w (l.map fun _ => 1)) (x::a)) c).testBit r with
            | false => rfl
            | true => obtain ⟨_, _, _, h, _⟩ := same r e; omega
          apply ih; apply kill_bit n lV h
          rintro ⟨r1, r2, r3, r4, a1, a2, a3, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩
          obtain ⟨T1, m1, e1, l1, t1⟩ := same r1 b1
          obtain ⟨T2, m2, e2, l2, t2⟩ := same r2 b2
          obtain ⟨T3, m3, e3, l3, t3⟩ := same r3 b3
          obtain ⟨T4, m4, e4, l4, t4⟩ := same r4 b4
          rw [e1] at e2 e3 e4
          obtain rfl := Option.some.inj e2; obtain rfl := Option.some.inj e3; obtain rfl := Option.some.inj e4
          have ll : ∀ r, r < (x::a).length → r < 17 := by intro r hr; omega
          refine no ⟨T1, m1, r1, r2, r3, r4, a1, a2, a3, l1, ?_⟩
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨(hy _ (ll _ l1)).symm.trans c1, t1⟩
          · exact ⟨(hy _ (ll _ l2)).symm.trans c2, t2⟩
          · exact ⟨(hy _ (ll _ l3)).symm.trans c3, t3⟩
          · exact ⟨(hy _ (ll _ l4)).symm.trans c4, t4⟩
    have e : ∀ N o, uz n w ft N1 o1 N o full (x::a) = force x (fun x =>
      force (Nat.land (thr (fun x => sigA N1 x o1) a) (sigA N1 x o1)) fun E =>
      force (vp N o (x::a)) fun V => force (Nat.xor (uz n w ft N1 o1 N o full a) (Nat.mod V 2305843009213693951)) fun U =>
        each n w V ft 200 E U) := fun _ _ => rfl
    rw [e]; simp only [force_eq]
    apply go
    show (_ ^^^ (_ % 2305843009213693951)).testBit i = true
    have lt : ∀ v, v % 2305843009213693951 < 2^i := fun v =>
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.mod_lt v (by omega)) (by decide : 2305843009213693951 < 2^64)) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_xor, prev, Nat.testBit_lt_two_pow (lt _)]; rfl

end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
