import LeapsInBounds.Proofs.Zarankiewicz17.Out

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! From a 4 by 4 free matrix to the searches: the load of `k` crossing lines is capped. -/
namespace Karp
open Z17 Z17Core Z17Core.Rect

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

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
