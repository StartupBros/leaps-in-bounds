module

public import LeapsInBounds.Proofs.BookRamseyB3.Once43

@[expose] public section

/-! The two omissions of the flanks are known as soon as the
corresponding directed edge is missing. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

theorem Tile.hits (f : Tile A x i j) (h : Avoiding 2 19 A)
    (o : Other A x i j p) (t : Out A x i j u) (bad : A p u = 0)
    (r : Out A x i j v) (ne : u ≠ v) : A p v = 1 := by
  obtain ⟨_,_,eq⟩ := f.unique_miss h o
  exact (h.binary _ _).resolve_left fun g => ne ((eq _ ⟨t,bad⟩).trans (eq _ ⟨r,g⟩).symm)

namespace Tour
variable {n : ℕ} (s : Tour A x n)

theorem inVoid (k t : ℕ) (lo : 3 ≤ t) (hi : t+2 ≤ n) (e : A (s.w k) (s.v (k+t)) = 0) :
    Out A (s.v k) (s.v (k+1)) (s.w k) (s.v (k+t)) := by
  refine ⟨s.far k (by omega) hi,?_,e⟩
  rw [show k+t=k+1+(t-1) by omega]
  exact s.far (k+1) (by omega) (by omega)

theorem frontHits (k t : ℕ) (lo : 5 ≤ t) (hi : t+2 ≤ n) (a : s.mark k)
    (e : A (s.w k) (s.v (k+t)) = 0) :
    A (s.p k) (s.v (k+t)) = 1 ∧ A (s.q k) (s.v (k+t)) = 1 := by
  have hn : 7 ≤ n := by omega
  have g := s.inVoid k t (by omega) hi e
  have l := s.inVoid k 3 (by decide) (by omega) (s.miss_three k)
  exact ⟨((s.wface k).flip s.h).hits s.h (s.ps k) (s.farRight k hn a).flip
      (s.pMiss k hn a) g.flip (s.distinct k (by omega) (by omega) (by omega)),
    (s.wface k).rot.hits s.h (s.qs k) l.rot ((s.qMark k hn).mp a)
      g.rot (s.distinct k (by omega) (by omega) (by omega))⟩

theorem backHits (k t : ℕ) (lo : 6 ≤ t) (hi : t+2 ≤ n) (a : s.mark k)
    (e : A (s.w (k+3)) (s.v (k+t)) = 0) :
    A (s.p (k+3)) (s.v (k+t)) = 1 ∧ A (s.q (k+3)) (s.v (k+t)) = 1 := by
  have hn : 7 ≤ n := by omega
  have g : Out A (s.v (k+3)) (s.v (k+4)) (s.w (k+3)) (s.v (k+t)) := by
    rw [show k+t=k+3+(t-3) by omega] at e ⊢
    exact s.inVoid (k+3) (t-3) (by omega) (by omega) e
  have l : Out A (s.v (k+3)) (s.v (k+4)) (s.w (k+3)) (s.v (k+1)) :=
    ⟨(s.h.symm _ _).trans (s.stepTwo (k+1)).1,(s.h.symm _ _).trans (s.mates (k+1)).full.1,
      s.left_two (k+1)⟩
  exact ⟨((s.wface (k+3)).flip s.h).hits s.h (s.ps (k+3)) l.flip
      ((s.pMark k hn).mp a) g.flip (s.distinct k (by omega) (by omega) (by omega)),
    (s.wface (k+3)).rot.hits s.h (s.qs (k+3)) (s.farLeft k hn a).rot (s.qMiss k a)
      g.rot (s.distinct k (a:=0) (by omega) (by omega) (by omega))⟩

theorem seventh (k : ℕ) (hn : 10 ≤ n) (a : s.mark k) : A (s.w k) (s.v (k+7)) = 1 := by
  apply (s.h.binary _ _).resolve_left
  intro m
  have u := s.frontHits k 6 (by decide) (by omega) a
    (s.once k 5 (by decide) (by omega) (s.fifth k a))
  have t := s.frontHits k 7 (by decide) (by omega) a m
  have p := s.spoke (k+6) ((s.pf k).full.blue s.h s.dx)
    ((s.h.symm _ _).trans u.1) ((s.h.symm _ _).trans t.1)
  have q := s.spoke (k+6) ((s.qf k).full.blue s.h s.dx)
    ((s.h.symm _ _).trans u.2) ((s.h.symm _ _).trans t.2)
  exact s.pdiff k (p.trans q.symm)

theorem flanksApart (k : ℕ) (a : s.mark k) {r t : V} (u : Full A x r)
    (l : A (s.w k) r = 1) (g : A (s.w (k+3)) t = 1) : r ≠ t := by
  rintro rfl
  exact sparse s.h s.dx (s.wf k) (s.wf (k+3)) u (s.meet k a) g ((s.h.symm _ _).trans l)

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At43
