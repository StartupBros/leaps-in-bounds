module

public import LeapsInBounds.Proofs.BookRamseyB3.Arrows43

@[expose] public section

/-! The six Q vertices are outside the three corners. Their targets
are distinguished by the failure of one common-neighbour equality. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

structure Detail (A : Mat) (x i j : V) : Prop where
  out : Out A x i j (Q A x i j)
  first : Full A x (Q A x i j)
  last : Full A j (Q A x i j)
  short : ¬ Full A i (Q A x i j)
  adj : A (P A x i j) (Q A x i j) = 1
  seesX : A (op A i j x) (Q A x i j) = 1
  seesI : A (op A x j i) (Q A x i j) = 1
  equiv : Bad A x i j ↔ A (op A x i j) (Q A x i j) = 0

namespace Tour
variable {n : ℕ} (s : Tour A x n)
theorem detail (k : ℕ) : Detail A x (s.v (k+1)) (s.v (k+2)) := by
  constructor <;> simp only [s.Qfront (k+1),s.Pfront (k+1),s.yForward (k+1),s.yBack k]
  · exact ⟨(s.wf (k+3)).1,(s.h.symm _ _).trans (s.left_two (k+1)),(s.left (k+2)).full.1⟩
  · exact s.wf _
  · exact (s.left (k+2)).full
  · intro u
    exact sparse s.h (s.val (k+1)) (s.stepTwo (k+1)) (s.mates (k+1)).full u
      (s.next (k+3)) (s.ws (k+3)).ip ((s.h.symm _ _).trans (s.ws (k+3)).xp)
  · exact (s.ws (k+3)).ip
  · exact s.w2 (k+1)
  · exact (s.ws (k+3)).xp
  · rw [s.outOne k,s.paired k,s.h.symm]
end Tour

theorem Tile.detail (f : Tile A x i j) (h : Avoiding 2 19 A) : Detail A x i j := by
  obtain ⟨n,hn,_,s,t,u⟩ := short_tour h f
  obtain ⟨k,rfl,rfl⟩ := s.at_start i j t u (s.long hn)
  exact s.detail (k+2)

theorem Tile.op_swap (f : Tile A x i j) (h : Avoiding 2 19 A) :
    op A i x j = op A x i j :=
  (f.flip h).rot.rot.other h |>.unique h ((f.flip h).rot.rot) (f.other h).swap

theorem Tile.targets (f : Tile A x i j) (h : Avoiding 2 19 A) : Q A x i j ≠ Q A j i x := by
  have g := f.flip h
  have b := (g.across h (g.other h)).rot.rot
  let y := op A x j i
  have t : Other A y x j (P A x i j) := (b.flip h).rot.rot.other h |>.swap
  have r : Other A y j x (P A j i x) := by
    unfold P
    rw [g.op_swap h]
    exact ((b.rot.rot.other h).swap)
  have e := f.detail h
  have e' := (f.flip h).rot.detail h
  intro eq
  have l := (b.pair h t r).seen _ (red_ne h e.seesI) e.adj (eq.symm ▸ e'.adj)
  exact absurd (l.1.symm.trans e.seesI) (by decide)

theorem Tile.directed (f : Tile A x i j) (h : Avoiding 2 19 A) :
    Bad A x i j → ¬ Bad A i x j := by
  intro a b
  have l := f.detail h
  have g := (f.flip h).rot.rot
  have r := g.detail h
  obtain ⟨_,_,eq⟩ := f.unique_miss h (f.other h)
  have t := r.equiv.mp b
  rw [f.op_swap h] at t
  have rev := r.out
  have m : Q A x i j = Q A i x j :=
    (eq _ ⟨l.out,l.equiv.mp a⟩).trans (eq _ ⟨⟨rev.2.1,rev.1,rev.2.2⟩,t⟩).symm
  exact r.short (m ▸ l.first)

namespace Tour
variable {n : ℕ} (s : Tour A x n)
theorem noTwo (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) (b : s.mark (k+2)) : False :=
  ((s.face (k+2)).flip s.h).directed s.h ((s.outTwo k).mpr a) ((s.inTwo (k+2) hn).mpr b)
end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At43
