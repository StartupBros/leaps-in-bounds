module

public import LeapsInBounds.Proofs.BookRamseyB3.Walk43
public import LeapsInBounds.Proofs.BookRamseyB3.MiddleWalks

@[expose] public section

/-! Local restrictions in an arbitrary cyclic link at order 43.
The two flanks p and q are the new pages on either side of w. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

def Blue (A : Mat) (x y : V) := x ≠ y ∧ A x y = 0

theorem Full.blue {A : Mat} {x y : V} (t : Full A x y) (h : Avoiding 2 19 A)
    (dx : deg A x = 14) : Blue A x y := by
  refine ⟨?_,t.1⟩
  rintro rfl
  have := t.2
  rw [Middle.self h,dx] at this
  contradiction

end LeapsInBounds.Proofs.BookRamseyB3.At43

namespace LeapsInBounds.Proofs.BookRamseyB3.At43.Tour
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Mat} {x y z : V} {n : ℕ} (s : Tour A x n)
set_option maxHeartbeats 2000000

noncomputable def w (i : ℕ) := op A (s.v i) (s.v (i+1)) x
noncomputable def p (i : ℕ) := op A (s.v i) (s.w i) (s.v (i+1))
noncomputable def q (i : ℕ) := op A (s.v (i+1)) (s.w i) (s.v i)

theorem ws (i : ℕ) : Other A (s.v i) (s.v (i+1)) x (s.w i) := (s.face i).rot.other s.h

theorem wface (i : ℕ) : Tile A (s.v i) (s.v (i+1)) (s.w i) :=
  (s.face i).rot.across s.h (s.ws i)

theorem wf (i : ℕ) : Full A x (s.w i) := (s.face i).rot.opposite s.h (s.ws i)

theorem wb (i : ℕ) : Blue A x (s.w i) := (s.wf i).blue s.h s.dx

theorem ps (i : ℕ) : Other A (s.v i) (s.w i) (s.v (i+1)) (s.p i) :=
  ((s.wface i).flip s.h).other s.h

theorem qs (i : ℕ) : Other A (s.v (i+1)) (s.w i) (s.v i) (s.q i) :=
  (s.wface i).rot.other s.h

theorem back (i : ℕ) : Other A (s.v i) (s.v (i+1)) (s.w i) x :=
  ⟨(s.h.symm _ _).trans (s.start i),(s.h.symm _ _).trans (s.start (i+1)),(s.ws i).ne.symm⟩

theorem pf (i : ℕ) : Joined A (s.v i) (s.v (i+1)) (s.w i) x (s.p i) :=
  (s.wface i).pair s.h (s.back i) (s.ps i)

theorem qf (i : ℕ) : Joined A (s.v (i+1)) (s.v i) (s.w i) x (s.q i) :=
  ((s.wface i).rot.flip s.h).pair s.h (s.back i).swap (s.qs i)

theorem pq (i : ℕ) : Joined A (s.w i) (s.v i) (s.v (i+1)) (s.p i) (s.q i) :=
  (s.wface i).rot.rot.pair s.h (s.ps i).swap (s.qs i).swap

theorem pdiff (i : ℕ) : s.p i ≠ s.q i := by
  intro eq
  have a := (s.qs i).xp
  rw [← eq] at a
  exact (s.wface i).face.empty _ (s.ps i).xp a (s.ps i).ip

theorem mates (i : ℕ) :
    Joined A x (s.v (i+1)) (s.v (i+2)) (s.v i) (s.v (i+3)) :=
  (s.face (i+1)).pair s.h (s.across i) (s.after (i+1))

theorem left (i : ℕ) : Joined A (s.v (i+1)) x (s.v (i+2)) (s.v i) (s.w (i+1)) :=
  ((s.face (i+1)).rot.flip s.h).pair s.h (s.across i).swap (s.ws (i+1))

theorem right (i : ℕ) : Joined A (s.v (i+1)) (s.v i) x (s.w i) (s.v (i+2)) :=
  ((s.face i).rot.rot.flip s.h).pair s.h (s.ws i).swap (s.after i).swap

theorem miss_two (i : ℕ) : A (s.w i) (s.v (i+2)) = 0 := (s.right i).full.1
theorem miss_three (i : ℕ) : A (s.w i) (s.v (i+3)) = 0 := by
  have f := (s.mates i)
  exact (s.h.binary _ _).resolve_right fun a => by
    have o := f.seen _ (s.ws i).ne (s.ws i).xp ((s.h.symm _ _).trans a)
    have := o.2.1
    rw [(s.ws i).ip] at this
    contradiction

theorem spoke (i : ℕ) (b : Blue A x y)
    (a : A (s.v i) y = 1) (c : A (s.v (i+1)) y = 1) : y = s.w i :=
  (two_only s.h (s.next i) ((s.h.symm _ _).trans (s.start i))
    ((s.h.symm _ _).trans (s.start (i+1))) (s.ws i).xp (s.ws i).ip
      (s.ws i).ne a c).resolve_left b.1.symm

theorem gap (i : ℕ) (t : Blue A x y) (a : A y (s.v i) = 1)
    (b : A y (s.v (i+3)) = 1) :
    A y (s.v (i+1)) = 0 ∧ A y (s.v (i+2)) = 0 := by
  have m := (s.mates i).seen y t.1 ((s.h.symm _ _).trans a) ((s.h.symm _ _).trans b)
  exact ⟨(s.h.symm _ _).trans m.2.1,(s.h.symm _ _).trans m.2.2⟩

theorem trail (i : ℕ) (t : Blue A x y) (a : A y (s.v (i+1)) = 0)
    (b : A y (s.v (i+2)) = 0) :
    (A y (s.v i) = 1 ∨ A y (s.v (i+3)) = 1) ∧
    (A y (s.v i) = 1 ∨ A y (s.w (i+1)) = 1) ∧
    (A y (s.v (i+3)) = 1 ∨ A y (s.w (i+1)) = 1) := by
  have g : Out A x (s.v (i+1)) (s.v (i+2)) y :=
    ⟨t.2,(s.h.symm _ _).trans a,(s.h.symm _ _).trans b⟩
  have u := (s.mates i).cover y g
  have v := (s.left i).cover y g.rot.flip
  have z := (s.right (i+1)).cover y g.rot.rot.flip
  rw [s.h.symm _ y,s.h.symm (s.v (i+3)) y] at u
  rw [s.h.symm _ y,s.h.symm (s.w (i+1)) y] at v
  rw [s.h.symm _ y,s.h.symm (s.v (i+3)) y] at z
  exact ⟨u,v,z.symm⟩

end LeapsInBounds.Proofs.BookRamseyB3.At43.Tour
