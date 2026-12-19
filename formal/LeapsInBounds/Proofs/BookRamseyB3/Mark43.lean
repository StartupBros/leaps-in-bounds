module

public import LeapsInBounds.Proofs.BookRamseyB3.Reverse43

@[expose] public section

/-! A missing edge between consecutive directed P vertices is detected
at either end of a four-step segment of the cyclic link. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

theorem Full.symm (t : Full A x i) (h : Avoiding 2 19 A) : Full A i x :=
  ⟨(h.symm _ _).trans t.1,(Diamond.comm h _ _).trans t.2⟩

def Bad (A : Mat) (x i j : V) : Prop := A (P A x i j) (P A i j x) = 0

namespace Tour
variable {n : ℕ} (s : Tour A x n)

def mark (s : Tour A x n) (k : ℕ) : Prop := A (s.w k) (s.v (k+4)) = 0

theorem stepTwo (k : ℕ) : Full A (s.v k) (s.v (k+2)) :=
  ((s.face k).flip s.h).opposite s.h (s.after k)

theorem meet (k : ℕ) (a : s.mark k) : A (s.w k) (s.w (k+3)) = 1 := by
  have t := s.trail (k+2) (s.wb k) (s.miss_three k) a
  exact t.2.1.resolve_left (by rw [s.miss_two]; decide)

theorem paired (k : ℕ) : s.mark k ↔ A (s.w (k+3)) (s.v k) = 0 := by
  have da := (s.right k).full.symm s.h
  have db := (s.left (k+2)).full
  constructor
  · intro a
    apply (s.h.binary _ _).resolve_right
    intro t
    exact sparse s.h (s.val (k+2)) da db ((s.stepTwo k).symm s.h)
      (s.meet k a) t (s.ws k).xp
  · intro t
    have b : Out A (s.v (k+1)) (s.v k) x (s.w (k+3)) :=
      ⟨(s.h.symm _ _).trans (s.left_two (k+1)),(s.h.symm _ _).trans t,(s.wf _).1⟩
    have r := ((s.right k).cover _ b).resolve_right
      (by rw [s.h.symm,s.left_one]; decide)
    apply (s.h.binary _ _).resolve_right
    intro a
    exact sparse s.h (s.val (k+2)) da db (s.stepTwo (k+2))
      r ((s.h.symm _ _).trans (s.ws (k+3)).ip) ((s.h.symm _ _).trans a)

theorem qPrev (k : ℕ) : A (s.q (k+2)) (s.v k) = 1 := by
  have t := reverse_red ((s.face (k+2)).flip s.h) s.h
  rw [s.Pback,s.Pright (k+2),s.h.symm] at t
  exact t

theorem farRight (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) :
    Out A (s.v k) (s.v (k+1)) (s.w k) (s.v (k+4)) := by
  refine ⟨s.far k (by decide) (by omega),?_,a⟩
  exact (s.mates (k+1)).full.1

theorem farLeft (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) :
    Out A (s.v (k+3)) (s.v (k+4)) (s.w (k+3)) (s.v k) :=
  ⟨(s.h.symm _ _).trans (s.mates k).full.1,
    (s.h.symm _ _).trans (s.far k (by decide) (by omega)),(s.paired k).mp a⟩

theorem pMiss (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) : A (s.p k) (s.v (k+4)) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro t
  have ne := s.spoke (k+3) ((s.pf k).full.blue s.h s.dx)
    ((s.h.symm _ _).trans (s.p3 k hn)) ((s.h.symm _ _).trans t)
  have e := (s.ps k).xp
  rw [ne,s.h.symm,(s.paired k).mp a] at e
  contradiction

theorem qMiss (k : ℕ) (a : s.mark k) : A (s.q (k+3)) (s.v k) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro t
  have ne := s.spoke k ((s.qf (k+3)).full.blue s.h s.dx)
    ((s.h.symm _ _).trans t) ((s.h.symm _ _).trans (s.qPrev (k+1)))
  have e := (s.qs (k+3)).xp
  unfold mark at a
  rw [ne,s.h.symm,a] at e
  contradiction

theorem qMark (k : ℕ) (hn : 7 ≤ n) : s.mark k ↔ A (s.q k) (s.v (k+3)) = 0 := by
  constructor
  · intro a
    have e := (s.pq k).cover _ (s.farRight k hn a).rot.rot
    have r := e.resolve_left (by rw [s.pMiss k hn a]; decide)
    exact (s.gap (k+1) ((s.qf k).full.blue s.h s.dx)
      ((s.h.symm _ _).trans (s.qs k).xp) r).2
  intro e
  have no : A (s.q k) (s.w (k+2)) ≠ 1 := fun u =>
    sparse s.h s.dx (s.wf k) (s.qf k).full (s.wf (k+2)) (s.qs k).ip u
      ((s.h.symm _ _).trans (s.w2 k))
  have r := (s.trail (k+1) ((s.qf k).full.blue s.h s.dx) (s.q2 k) e).2.2.resolve_right no
  have ne := s.distinct k (a:=1) (b:=4) (by omega) (by omega) (by decide)
  exact ((s.qf k).seen _ ne (s.start _) r).2.2

theorem pMark (k : ℕ) (hn : 7 ≤ n) : s.mark k ↔ A (s.p (k+3)) (s.v (k+1)) = 0 := by
  constructor
  · intro a
    have e := (s.pq (k+3)).cover _ (s.farLeft k hn a).rot.rot
    have r := e.resolve_right (by rw [s.qMiss k a]; decide)
    exact (s.gap k ((s.pf (k+3)).full.blue s.h s.dx) r
      ((s.h.symm _ _).trans (s.ps (k+3)).xp)).1
  intro e
  have no : A (s.p (k+3)) (s.w (k+1)) ≠ 1 := fun u =>
    sparse s.h s.dx (s.wf (k+3)) (s.pf (k+3)).full (s.wf (k+1)) (s.ps (k+3)).ip u
      (s.w2 (k+1))
  have r := (s.trail k ((s.pf (k+3)).full.blue s.h s.dx) e (s.pBack (k+2))).2.1.resolve_right no
  have ne := s.distinct k (a:=3) (b:=0) (by omega) (by omega) (by decide)
  exact (s.paired k).mpr ((s.pf (k+3)).seen _ ne (s.start k) r).2.2

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At43
