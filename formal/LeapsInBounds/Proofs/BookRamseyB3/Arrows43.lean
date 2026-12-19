module

public import LeapsInBounds.Proofs.BookRamseyB3.Mark43

@[expose] public section

/-! Four tests for missing cyclic edges in one oriented tile. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43.Tour
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Mat} {x y z : V} {n : ℕ} (s : Tour A x n)
set_option maxHeartbeats 2000000

theorem outOne (k : ℕ) : Bad A x (s.v (k+1)) (s.v (k+2)) ↔ s.mark k := by
  unfold Bad mark
  rw [s.Pfront (k+1),s.Pprev k,s.h.symm]

theorem outTwo (k : ℕ) : Bad A x (s.v (k+3)) (s.v (k+2)) ↔ s.mark k := by
  unfold Bad
  rw [s.Pback k,s.Pnext (k+2),s.h.symm]
  exact (s.paired k).symm

theorem inOne (k : ℕ) (hn : 7 ≤ n) :
    Bad A (s.v (k+3)) x (s.v (k+4)) ↔ s.mark k := by
  unfold Bad
  rw [s.Pleft (k+3),s.Pback (k+1)]
  exact (s.pMark k hn).symm

theorem inTwo (k : ℕ) (hn : 7 ≤ n) :
    Bad A (s.v (k+1)) x (s.v k) ↔ s.mark k := by
  unfold Bad
  rw [s.Pright k,s.Pfront k]
  exact (s.qMark k hn).symm

theorem noThree (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) (b : s.mark (k+3)) : False := by
  have f := (s.wface (k+3)).flip s.h
  obtain ⟨_,_,eq⟩ := f.unique_miss s.h (s.ps (k+3))
  have l : Out A (s.v (k+3)) (s.v (k+4)) (s.w (k+3)) (s.v (k+1)) :=
    ⟨(s.h.symm _ _).trans (s.stepTwo (k+1)).1,
    (s.h.symm _ _).trans (s.mates (k+1)).full.1,s.left_two (k+1)⟩
  have e := (eq _ ⟨l.flip,(s.pMark k hn).mp a⟩).trans
    (eq _ ⟨(s.farRight (k+3) hn b).flip,s.pMiss (k+3) hn b⟩).symm
  exact s.distinct (k+1) (a:=0) (b:=6) (by omega) (by omega) (by decide) e

theorem at_start (i j : V) (hi : s.v 0=i) (hj : s.v 1=j) (hn : 7 ≤ n) :
    ∃ k, s.v (k+3) = i ∧ s.v (k+4) = j := by
  refine ⟨n-3,?_,?_⟩
  · rw [show n-3+3=0+n by omega,s.period,hi]
  rw [show n-3+4=1+n by omega,s.period,hj]

end LeapsInBounds.Proofs.BookRamseyB3.At43.Tour
