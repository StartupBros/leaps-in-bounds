module

public import LeapsInBounds.Proofs.BookRamseyB3.Hits43

@[expose] public section

/-! Two consecutive marks force seven common red neighbours
of the vertices in columns 6 and 8. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

theorem five_card {a b c d e : V}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ({a,b,c,d,e} : Finset V).card = 5 := by
  rw [card_insert_of_notMem (by simp [ab,ac,ad,ae]),
    card_insert_of_notMem (by simp [bc,bd,be]),card_insert_of_notMem (by simp [cd,ce]),
    card_pair de]

namespace Tour
variable {n : ℕ} (s : Tour A x n)

theorem crowded (k : ℕ) (S : Finset V) (num : S.card = 5)
    (ok : ∀ z ∈ S, Full A x z ∧ A z (s.v (k+6)) = 1 ∧ A z (s.v (k+8)) = 1) :
    False := by
  have hm : s.v (k+7) ∉ S := by
    intro hz
    have := (ok _ hz).1.1
    rw [s.start] at this
    contradiction
  have hx : x ∉ insert (s.v (k+7)) S := by
    intro hz
    rcases mem_insert.mp hz with e | m
    · exact red_ne s.h (s.start _) e
    exact ((ok _ m).1.blue s.h s.dx).1 rfl
  have sub : insert x (insert (s.v (k+7)) S) ⊆ redCommon A (s.v (k+6)) (s.v (k+8)) := by
    intro z hz
    apply mem_redCommon.mpr
    rcases mem_insert.mp hz with rfl | t
    · exact ⟨(s.h.symm _ _).trans (s.start _),(s.h.symm _ _).trans (s.start _)⟩
    rcases mem_insert.mp t with rfl | m
    · exact ⟨s.next (k+6),(s.h.symm _ _).trans (s.next (k+7))⟩
    exact ⟨(s.h.symm _ _).trans (ok _ m).2.1,(s.h.symm _ _).trans (ok _ m).2.2⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem hx,card_insert_of_notMem hm,num] at le
  have := cap s.h (s.val (k+6)) (s.val (k+8)) (s.apart (k+6))
  have := card_redCommon s.h (s.v (k+6)) (s.v (k+8))
  omega

theorem noAdjacent (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) (b : s.mark (k+1)) : False := by
  have h10 := s.atLeastTen k hn a b
  have f6 := s.frontHits k 6 (by decide) (by omega) a
    (s.once k 5 (by decide) (by omega) (s.fifth k a))
  have f8 := s.frontHits k 8 (by decide) (by omega) a
    (s.once k 7 (by decide) (by omega) (s.seventh k h10 a))
  have g6 := s.backHits k 6 (by decide) (by omega) a (s.miss_three (k+3))
  have r7 : A (s.w (k+3)) (s.v (k+7)) = 1 := (s.h.binary _ _).resolve_left (s.noThree k hn a)
  have g8 := s.backHits k 8 (by decide) (by omega) a
    (s.once (k+3) 4 (by decide) (by omega) r7)
  have ne {z : V} (m : A z (s.v (k+2)) = 0) : z ≠ s.w (k+1) := by
    rintro rfl
    have t : A (s.w (k+1)) (s.v (k+2)) = 1 := (s.h.symm _ _).trans (s.ws (k+1)).ip
    exact absurd (m.symm.trans t) (by decide)
  apply s.crowded k {s.p k,s.q k,s.p (k+3),s.q (k+3),s.w (k+1)}
  · exact five_card (s.pdiff k)
      (s.flanksApart k a (s.pf k).full (s.ps k).ip (s.ps (k+3)).ip)
      (s.flanksApart k a (s.pf k).full (s.ps k).ip (s.qs (k+3)).ip) (ne (s.p2 k))
      (s.flanksApart k a (s.qf k).full (s.qs k).ip (s.ps (k+3)).ip)
      (s.flanksApart k a (s.qf k).full (s.qs k).ip (s.qs (k+3)).ip) (ne (s.q2 k))
      (s.pdiff (k+3)) (ne (s.pBack (k+2))) (ne (s.qBack (k+2)))
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact ⟨(s.pf k).full,f6.1,f8.1⟩
  · exact ⟨(s.qf k).full,f6.2,f8.2⟩
  · exact ⟨(s.pf (k+3)).full,g6.1,g8.1⟩
  · exact ⟨(s.qf (k+3)).full,g6.2,g8.2⟩
  · exact ⟨s.wf _,s.fifth (k+1) b,s.seventh (k+1) h10 b⟩

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At43
