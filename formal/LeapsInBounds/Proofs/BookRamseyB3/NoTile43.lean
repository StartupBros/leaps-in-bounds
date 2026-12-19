module

public import LeapsInBounds.Proofs.BookRamseyB3.Crowd43

@[expose] public section

/-! The six outside points have at least two defects. Two defects
cannot share a side or meet at a corner. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

def Touch (A : Mat) (x i j : V) := Bad A x i j ∨ Bad A i x j

theorem Tile.noBoth (f : Tile A x i j) (h : Avoiding 2 19 A)
    (a : Touch A x i j) (b : Touch A x j i) : False := by
  obtain ⟨n,hn,_,s,t,u⟩ := short_tour h f
  have l := s.long hn
  obtain ⟨k,rfl,rfl⟩ := s.at_start i j t u l
  rcases a with a|a <;> rcases b with b|b
  · exact s.noAdjacent (k+1) l ((s.outTwo (k+1)).mp b) ((s.outOne (k+2)).mp a)
  · exact s.noAdjacent (k+2) l ((s.outOne (k+2)).mp a) ((s.inTwo (k+3) l).mp b)
  · exact s.noAdjacent k l ((s.inOne k l).mp a) ((s.outTwo (k+1)).mp b)
  · exact s.noThree k l ((s.inOne k l).mp a) ((s.inTwo (k+3) l).mp b)

structure Clear (A : Mat) (x i j z : V) : Prop where
  out : Out A x i j z
  hitX : A (op A i j x) z = 1
  hitI : A (op A x j i) z = 1
  hitJ : A (op A x i j) z = 1

theorem Tile.clear (f : Tile A x i j) (h : Avoiding 2 19 A) (a : ¬ Bad A x i j) :
    Clear A x i j (Q A x i j) := by
  have l := f.detail h
  exact ⟨l.out,l.seesX,l.seesI,(h.binary _ _).resolve_left (mt l.equiv.mpr a)⟩

theorem Tile.unrot (f : Tile A x i j) (h : Avoiding 2 19 A)
    (c : Clear A i j x z) : Clear A x i j z := by
  have r := c.hitX
  rw [(f.flip h).op_swap h] at r
  have t := c.hitI
  rw [f.op_swap h] at t
  exact ⟨c.out.rot.rot,c.hitJ,r,t⟩

theorem Tile.unflip (f : Tile A x i j) (h : Avoiding 2 19 A)
    (c : Clear A x j i z) : Clear A x i j z := by
  have r := c.hitX
  rw [f.rot.op_swap h] at r
  exact ⟨c.out.flip,r,c.hitJ,c.hitI⟩

theorem Tile.four (f : Tile A x i j) (h : Avoiding 2 19 A)
    (S : Finset V) (ok : ∀ z ∈ S, Clear A x i j z) : S.card ≤ 4 := by
  have g := f.flip h
  obtain ⟨a,⟨oa,ma⟩,_⟩ := f.rot.unique_miss h (f.rot.other h)
  obtain ⟨b,⟨ob,mb⟩,_⟩ := g.unique_miss h (g.other h)
  obtain ⟨c,⟨oc,mc⟩,_⟩ := f.unique_miss h (f.other h)
  have ab : a ≠ b := by
    rintro rfl
    have t := (f.rot.rot.pair h (g.other h).swap (f.rot.other h).swap).cover a oa.rot
    rw [mb,ma] at t
    norm_num at t
  have ac : a ≠ c := by
    rintro rfl
    have t := (f.rot.pair h (f.rot.other h) (f.other h).swap).cover a oa
    rw [ma,mc] at t
    norm_num at t
  have bc : b ≠ c := by
    rintro rfl
    have t := (f.pair h (f.other h) (g.other h)).cover b ob.flip
    rw [mc,mb] at t
    norm_num at t
  have na : a ∉ S := fun t => absurd (ma.symm.trans (ok a t).hitX) (by decide)
  have nb : b ∉ S := fun t => absurd (mb.symm.trans (ok b t).hitI) (by decide)
  have nc : c ∉ S := fun t => absurd (mc.symm.trans (ok c t).hitJ) (by decide)
  have sub : insert a (insert b (insert c S)) ⊆ exterior A x i j := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|rfl|t
    · exact oa.rot.rot
    · exact ob.flip
    · exact oc
    · exact (ok z t).out
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [ab,ac,na]),card_insert_of_notMem (by simp [bc,nb]),
    card_insert_of_notMem nc,f.count h] at le
  omega

theorem separate (t : ¬ Full A i p) (e : Full A i q) : p ≠ q := by
  rintro rfl
  exact t e

theorem Tile.someBad (f : Tile A x i j) (h : Avoiding 2 19 A) :
    Bad A i x j ∨ Bad A x j i ∨ Bad A j x i ∨ Bad A i j x ∨ Bad A j i x := by
  by_contra! bad
  obtain ⟨l,m,r,d,e⟩ := bad
  have g := f.flip h
  have c1 := g.rot.rot.detail h
  have c2 := g.detail h
  have c3 := f.rot.rot.detail h
  have c4 := f.rot.detail h
  have c5 := g.rot.detail h
  have size := five_card (separate c1.short c2.first) (g.rot.rot.targets h)
    (separate c1.short c4.last) (separate c1.short c5.last)
    (separate c2.short c3.first) (g.targets h) (separate c2.short c5.first)
    (separate c3.short c4.last) (separate c3.short c5.last) (separate c4.short c5.first)
  have low : ({Q A i x j,Q A x j i,Q A j x i,Q A i j x,Q A j i x} : Finset V).card ≤ 4 := by
    apply f.four h
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact f.unflip h (g.unrot h (g.rot.unrot h (g.rot.rot.clear h l)))
    · exact f.unflip h (g.clear h m)
    · exact f.unrot h (f.rot.unrot h (f.rot.rot.clear h r))
    · exact f.unrot h (f.rot.clear h d)
    · exact f.unflip h (g.unrot h (g.rot.clear h e))
  rw [size] at low
  omega

theorem Tile.not_bad (f : Tile A x i j) (h : Avoiding 2 19 A) : ¬ Bad A x i j := by
  intro b
  obtain a|a|a|a|a := f.someBad h
  · exact f.directed h b a
  · exact f.noBoth h (.inl b) (.inl a)
  · exact f.noBoth h (.inl b) (.inr a)
  · exact (f.flip h).rot.rot.noBoth h (.inr b) (.inl a)
  · exact (f.flip h).rot.rot.noBoth h (.inr b) (.inr a)

theorem no_tile (h : Avoiding 2 19 A) (f : Tile A x i j) : False := by
  have g := f.flip h
  obtain a|a|a|a|a := f.someBad h
  · exact g.rot.rot.not_bad h a
  · exact g.not_bad h a
  · exact f.rot.rot.not_bad h a
  · exact f.rot.not_bad h a
  · exact g.rot.not_bad h a

end LeapsInBounds.Proofs.BookRamseyB3.At43
