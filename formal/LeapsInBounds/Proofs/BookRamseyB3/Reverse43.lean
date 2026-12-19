module

public import LeapsInBounds.Proofs.BookRamseyB3.Length43

@[expose] public section

/-! In a tile with corners x,i,j, P x i j is the new page on the side
through x and the page opposite i. Q is the next page across the side
away from x. The two orders of a side give red-adjacent P vertices. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

noncomputable def P (A : Mat) (x i j : V) := op A x (op A x j i) j
noncomputable def Q (A : Mat) (x i j : V) := op A (op A x j i) (P A x i j) x

namespace Tour
variable {n : ℕ} (s : Tour A x n)
theorem yForward (k : ℕ) : op A x (s.v (k+1)) (s.v k) = s.v (k+2) :=
  let f := (s.face k).flip s.h
  (f.other s.h).unique s.h f (s.after k)

theorem yBack (k : ℕ) : op A x (s.v (k+1)) (s.v (k+2)) = s.v k :=
  ((s.face (k+1)).other s.h).unique s.h (s.face (k+1)) (s.across k)

theorem ySwap (k : ℕ) :
    op A (s.v (k+1)) (s.v k) x = s.w k :=
  ((s.face k).rot.rot.flip s.h).other s.h |>.unique s.h
    ((s.face k).rot.rot.flip s.h) (s.ws k).swap

theorem Pfront (k : ℕ) : P A x (s.v k) (s.v (k+1)) = s.v (k+3) := by
  unfold P
  rw [s.yForward]
  exact s.yForward (k+1)

theorem Pback (k : ℕ) : P A x (s.v (k+3)) (s.v (k+2)) = s.v k := by
  unfold P
  rw [s.yBack (k+1),s.yBack]

theorem Qfront (k : ℕ) : Q A x (s.v k) (s.v (k+1)) = s.w (k+2) := by
  unfold Q
  rw [s.Pfront,s.yForward]
  rfl

theorem Pleft (k : ℕ) : P A (s.v k) x (s.v (k+1)) = s.p k := rfl

theorem Pright (k : ℕ) : P A (s.v (k+1)) x (s.v k) = s.q k := by
  unfold P
  rw [s.ySwap]
  rfl

theorem Pprev (k : ℕ) : P A (s.v (k+1)) (s.v (k+2)) x = s.w k := by
  unfold P
  have f := (s.face (k+1)).rot.flip s.h
  have e := (f.other s.h).unique s.h f (s.across k).swap
  rw [e,s.ySwap]

theorem Pnext (k : ℕ) : P A (s.v (k+1)) (s.v k) x = s.w (k+1) := by
  unfold P
  have f := (s.face k).rot.rot
  have e := (f.other s.h).unique s.h f (s.after k).swap
  rw [e]
  rfl

theorem p1 (k : ℕ) : A (s.p k) (s.v (k+1)) = 0 :=
  (s.h.symm _ _).trans (((s.wface k).flip s.h).opposite s.h (s.ps k)).1

theorem q0 (k : ℕ) : A (s.q k) (s.v k) = 0 :=
  (s.h.symm _ _).trans ((s.wface k).rot.opposite s.h (s.qs k)).1

theorem p2 (k : ℕ) : A (s.p k) (s.v (k+2)) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro e
  have r := ((s.pf k).seen _ (s.apart k) (s.start _) e).2.1
  rw [s.next] at r
  contradiction

theorem q2 (k : ℕ) : A (s.q k) (s.v (k+2)) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro e
  have r := ((s.qf k).seen _ (red_ne s.h (s.next (k+1))) (s.start _) e).1
  rw [s.next] at r
  contradiction

theorem pBack (k : ℕ) : A (s.p (k+1)) (s.v k) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro e
  have r := ((s.pf (k+1)).seen _ (red_ne s.h (s.next k)).symm (s.start _) e).1
  rw [s.h.symm,s.next] at r
  contradiction

theorem qBack (k : ℕ) : A (s.q (k+1)) (s.v k) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro e
  have r := ((s.qf (k+1)).seen _ (s.apart k).symm (s.start _) e).2.1
  rw [s.h.symm,s.next] at r
  contradiction

theorem p3 (k : ℕ) (hn : 7 ≤ n) : A (s.p k) (s.v (k+3)) = 1 := by
  apply (s.h.binary _ _).resolve_left
  intro m
  have f := (s.pf k).full
  have g := f.blue s.h s.dx
  have e := s.trail (k+1) g (s.p2 k) m
  have u := e.1.resolve_left (by rw [s.p1]; decide)
  have t := e.2.1.resolve_left (by rw [s.p1]; decide)
  have ne : s.v k ≠ s.v (k+4) := s.distinct k (a:=0) (b:=4) (by omega) (by omega) (by decide)
  have a := ((s.pf k).seen _ ne (s.start _) u).2.2
  have l := s.trail (k+1) (s.wb k) (s.miss_two k) (s.miss_three k)
  have b := l.2.2.resolve_left (by rw [a]; decide)
  exact sparse s.h s.dx (s.wf k) f (s.wf (k+2)) (s.ps k).ip t ((s.h.symm _ _).trans b)

end Tour

theorem reverse_red (f : Tile A x i j) (h : Avoiding 2 19 A) :
    A (P A x i j) (P A i x j) = 1 := by
  obtain ⟨n,hn,_,s,rfl,rfl⟩ := short_tour h f
  rw [s.Pfront 0,s.Pleft 0,s.h.symm]
  exact s.p3 0 (s.long hn)

namespace Tour
variable {n : ℕ} (s : Tour A x n)

theorem w2 (k : ℕ) : A (s.w k) (s.w (k+2)) = 1 := by
  have a := reverse_red (s.face (k+1)).rot s.h
  rw [s.Pprev,s.Pnext (k+1)] at a
  exact a

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At43
