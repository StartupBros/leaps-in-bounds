import LeapsInBounds.Proofs.Zarankiewicz18.Out

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! From a 4 by 4 free matrix to the searches: the load of `k` crossing lines is capped. -/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

theorem getD_mem {l : List I} {r : Nat} (h : r < l.length) : l.getD r 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem getD_ne {l : List I} (nd : l.Nodup) {r s : Nat} (h : s < r) (hr : r < l.length) : l.getD r 0 ≠ l.getD s 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  intro e
  have := (List.Nodup.getElem_inj_iff nd).mp e; omega

theorem k44 {M : Square} (free : Free M) {ρ : List I} (nd : ρ.Nodup) {r1 r2 r3 r4 : Nat} (a : r2 < r1) (b : r3 < r2)
    (c : r4 < r3) (d : r1 < ρ.length) {C : List I} (hC : C.Nodup) (len : C.length = 4)
    (h : ∀ r ∈ [r1,r2,r3,r4], ∀ j ∈ C, M (ρ.getD r 0) j = true) : False := by
  have := free [ρ.getD r1 0, ρ.getD r2 0, ρ.getD r3 0, ρ.getD r4 0] C (by
    have e1 := getD_ne nd a d; have e2 := getD_ne nd (by omega : r3 < r1) d; have e3 := getD_ne nd (by omega : r4 < r1) d
    have e4 := getD_ne nd b (by omega); have e5 := getD_ne nd (by omega : r4 < r2) (by omega); have e6 := getD_ne nd c (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨e1, e2, e3⟩, ⟨e4, e5⟩, e6⟩) hC (by simp) (by
    intro i hi j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact h _ (by simp) j hj)
  omega

/-- The columns named by a column set. -/
def colsOf (k : Nat) (cs : List I) (T : Nat) : List I := ((List.range k).filter fun j => T.testBit j).map fun j => cs.getD j 0

theorem colsOf_nodup {k : Nat} {cs : List I} (nd : cs.Nodup) (hk : cs.length = k) (T : Nat) : (colsOf k cs T).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro x hx y hy e
  have hx := List.mem_range.mp (List.mem_filter.mp hx).1; have hy := List.mem_range.mp (List.mem_filter.mp hy).1
  rcases Nat.lt_trichotomy x y with l | l | l
  · exact (getD_ne nd l (by omega) e.symm).elim
  · exact l
  · exact (getD_ne nd l (by omega) e).elim

theorem colsOf_mem {k : Nat} {cs : List I} (hk : cs.length = k) {T : Nat} : ∀ j ∈ colsOf k cs T, j ∈ cs := by
  intro j hj
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
  exact getD_mem (by have := List.mem_range.mp (List.mem_filter.mp hs).1; omega)

theorem rowAt_encode {M : Square} {rs cs : List I} {r : Nat} (h : r < rs.length) :
    rowAt (encode M rs cs) r = mask (M (rs.reverse.getD r 0)) cs := by
  unfold rowAt encode
  rw [← List.map_reverse, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h)]; rfl

theorem colsOf_hit {M : Square} {rs cs : List I} {k T r : Nat} (hk : cs.length = k) (hr : r < rs.length)
    (h : ∀ j < k, T.testBit j = true → (rowAt (encode M rs cs) r).testBit j = true) :
    ∀ j ∈ colsOf k cs T, M (rs.reverse.getD r 0) j = true := by
  intro j hj
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
  obtain ⟨a, b⟩ := List.mem_filter.mp hs
  have a := List.mem_range.mp a
  have := h s a b
  rwa [rowAt_encode hr, mask_bit _ 0 _ _ (by omega)] at this

theorem card_mask (p : I → Bool) (ρ : List I) :
    ((List.range ρ.length).filter fun r => (mask p ρ).testBit r).length = (ρ.filter p).length := by
  induction ρ with
  | nil => rfl
  | cons x ρ ih =>
    have d : mask p (x::ρ) / 2 = mask p ρ := by simp only [mask]; split <;> omega
    have z : (mask p (x::ρ)).testBit 0 = p x := by have := mask_bit p 0 (x::ρ) 0 (by simp); simpa using this
    have s : ((fun r => (mask p (x::ρ)).testBit r) ∘ Nat.succ) = fun r => (mask p ρ).testBit r := by
      funext r; simp only [Function.comp, Nat.succ_eq_add_one, Nat.testBit_succ, d]
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, z, List.filter_map, s, List.filter_cons]
    cases p x <;> simp [ih]

theorem leaf_sound {n ft gt : Nat → Nat} {N1 : List Nat} {o1 w k full W need dmax d o3 o2 : Nat} {l3 l2 N3 N2 : List Nat} {Y : Nat → Nat} {test : Nat → Nat → Nat}
    (hw : 17 ≤ w) (hn : ∀ r < 17, ∀ i (h : i < (subs 17 11).length), (n r).testBit (i+64) = (subs 17 11)[i].testBit r)
    (hf : ∀ i < (subs 17 11).length, full.testBit (i+64) = true)
    (e3 : N3 = (List.range k).map (avoid w l3)) (e3' : o3 = pack w (l3.map fun _ => 1))
    (e2 : N2 = (List.range k).map (avoid w l2)) (e2' : o2 = pack w (l2.map fun _ => 1))
    (c3 : ∀ T ∈ l3, ((List.range k).filter fun j => T.testBit j).length = 3)
    (c2 : ∀ T ∈ l2, ((List.range k).filter fun j => T.testBit j).length = 2)
    {M : Square} (free : Free M) {rs cs os : List I} (lr : rs.length = 17) (nr : rs.Nodup) (hk : cs.length = k)
    (nc : (cs ++ os).Nodup)
    (h : leaf n w ft gt N1 o1 N3 o3 N2 o2 full Y test W need dmax d (encode M rs cs) = true) :
    (os.map fun o => (rs.filter fun i => M i o).length).sum + need + d + dmax + 11 ≤ W + os.length * 10 - 60 := by
  subst e3 e3' e2 e2'
  obtain ⟨h1, h⟩ := cond_and h
  rw [force_eq] at h
  have h1 := Nat.le_of_ble_eq_true h1
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp nc
  have nr' : rs.reverse.Nodup := List.nodup_reverse.mpr nr
  have la : (encode M rs cs).length = 17 := by simp [encode, lr]
  have lrr : rs.reverse.length = 17 := by simp [lr]
  let y : I → Nat := fun o => mask (fun i => M i o) rs.reverse
  have yb : ∀ o r, r < 17 → (y o).testBit r = M (rs.reverse.getD r 0) o := fun o r hr => mask_bit _ 0 _ _ (by omega)
  have f := fin_sound (w := w) hn (fun t r hr => by
      obtain ⟨_, _, l, _⟩ := vp_field (by omega) (by omega) hr; omega) _ _ (os.map y) h (by
      intro z hz
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
      refine ⟨by have := fits (fun i => M i o) rs.reverse; rwa [lrr] at this, ?_⟩
      intro i hi sub
      apply uz_bit (by omega) hw (hf i hi) (fun r hr => hn r hr i hi) _ (by omega)
      rintro ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, a4, hh⟩
      rw [la] at a4
      have oc : o ∉ colsOf k cs T := fun m => n3 o (colsOf_mem hk o m) o ho rfl
      refine k44 free nr' a1 a2 a3 (by omega) (C := o :: colsOf k cs T) (List.nodup_cons.mpr ⟨oc, colsOf_nodup n1 hk T⟩)
        (by rw [List.length_cons, colsOf, List.length_map, c3 T hT]) ?_
      intro r hr j hj
      obtain ⟨b1, b2⟩ := hh r hr
      have lt : r < 17 := by simp at hr; omega
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [← yb _ r lt]; exact sub r b1
      · exact colsOf_hit hk (by omega) b2 j hj) (by
      rw [List.pairwise_map]
      refine (List.Pairwise.imp_of_mem ?_ n2)
      rintro o o' ho ho' ne ⟨t, r1, r2, r3, r4, a1, a2, a3, ⟨b1, b2, b3, b4⟩, c, c'⟩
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
      have hit : r < 17 ∧ (y o).testBit r = true ∧ (y o').testBit r = true ∧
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
      · exact colsOf_hit hk (by omega) hit.2.2.2 j hj)
  have e : (os.map y).map card = os.map fun o => (rs.filter fun i => M i o).length := by
    rw [List.map_map]; apply List.map_congr_left; intro o _
    have := card_mask (fun i => M i o) rs.reverse
    rw [lrr] at this
    show card (y o) = _
    unfold card; rw [this, List.filter_reverse, List.length_reverse]
  rw [e, List.length_map] at f
  have k : W - (71 + need + d + dmax) + (71 + need + d + dmax) = W := by omega
  show _ ≤ _
  have f' : (os.map fun o => (rs.filter fun i => M i o).length).sum ≤ os.length * 10 + (W - (71 + need + d + dmax)) := f
  omega

end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
