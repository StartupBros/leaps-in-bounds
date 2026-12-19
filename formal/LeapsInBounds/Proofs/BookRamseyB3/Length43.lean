module

public import LeapsInBounds.Proofs.BookRamseyB3.Ring43

@[expose] public section

/-! There are 28 blue neighbours with 11 hits at each spoke.
On a five-cycle each needs two hits. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43.Tour
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {A : Mat} {x y z : V} {n : ℕ} (s : Tour A x n)
set_option maxHeartbeats 2000000

include s in
theorem pool_size : (blueNeighbors A x).card = 28 := by
  have size := card_redNeighbors s.h x
  have dx := s.dx
  have sub : insert x (redNeighbors A x) ∪ blueNeighbors A x = univ := by
    ext y
    simp only [mem_union,mem_insert,mem_redNeighbors,mem_blueNeighbors,mem_univ,iff_true]
    rcases s.h.binary x y with t | t <;> by_cases e : x = y <;> tauto
  have dis : Disjoint (insert x (redNeighbors A x)) (blueNeighbors A x) := by
    rw [disjoint_left]
    intro y a b
    obtain ⟨ne,z⟩ := mem_blueNeighbors.mp b
    rcases mem_insert.mp a with rfl | hy
    · exact ne rfl
    have := mem_redNeighbors.mp hy
    omega
  have eq := card_union_of_disjoint dis
  rw [sub,card_univ,Fintype.card_fin,card_insert_of_notMem (by simp [s.h.loopless])] at eq
  omega

include s in
theorem outside (i : V) :
    (∑ y ∈ blueNeighbors A x, A i y) = deg A i - common A x i - A i x := by
  have eq (y : V) : (if y ∈ blueNeighbors A x then A i y else 0) =
      A i y - A x y * A i y - (if y = x then A i x else 0) := by
    by_cases e : y = x
    · subst y
      simp [s.h.loopless]
    rcases s.h.binary x y with a | a <;> simp [a,e,Ne.symm e]
  rw [← univ_inter (blueNeighbors A x),← filter_mem_eq_inter,sum_filter]
  simp only [eq,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← Diamond.cross s.h,deg]

theorem column (i : ℕ) : (∑ y ∈ blueNeighbors A x, A (s.v i) y) = 11 := by
  rw [s.outside,s.val,(s.face i).a,s.h.symm,s.start]
  decide

include s in
theorem five (r : n = 5) : False := by
  subst n
  have eq (i : ℕ) : s.v (i+5) = s.v i := s.period i
  have lower (y : V) (hy : y ∈ blueNeighbors A x) :
      2 ≤ A (s.v 0) y + A (s.v 1) y + A (s.v 2) y + A (s.v 3) y + A (s.v 4) y := by
    have t : Blue A x y := mem_blueNeighbors.mp hy
    have row (i : ℕ) : 1 ≤ A y (s.v i) + A y (s.v (i+1)) +
        A y (s.v (i+2)) + A y (s.v (i+3)) := by
      have f := fun a b => (s.trail i t a b).1
      have := s.h.binary y (s.v i)
      have := s.h.binary y (s.v (i+1))
      have := s.h.binary y (s.v (i+2))
      have := s.h.binary y (s.v (i+3))
      omega
    have a := row 0
    have b := row 1
    have c := row 2
    have d := row 3
    have e := row 4
    have s5 : s.v 5 = s.v 0 := eq 0
    have s6 : s.v 6 = s.v 1 := eq 1
    have s7 : s.v 7 = s.v 2 := eq 2
    norm_num [s5,s6,s7] at a b c d e
    simp only [s.h.symm _ y]
    omega
  have ct := sum_le_sum lower
  simp only [sum_const,s.pool_size,nsmul_eq_mul,sum_add_distrib,s.column] at ct
  norm_num at ct

theorem left_two (i : ℕ) : A (s.w (i+2)) (s.v i) = 0 := by
  have a := (s.ws (i+2)).xp
  have b := (s.ws (i+2)).ip
  apply (s.h.binary _ _).resolve_right
  intro e
  have u := (s.gap i (s.wb (i+2)) e ((s.h.symm _ _).trans b)).2
  rw [s.h.symm,a] at u
  contradiction

theorem left_one (i : ℕ) : A (s.w (i+1)) (s.v i) = 0 :=
  (s.h.symm _ _).trans (s.left i).full.1

include s in
theorem long (hn : 3 ≤ n) : 7 ≤ n := by
  by_contra! short
  rcases (show n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega) with e|e|e|e
  · subst n
    have a := s.miss_three 0
    rw [s.period,s.h.symm,(s.ws 0).xp] at a
    contradiction
  · subst n
    have a := (s.mates 0).full.1
    have b := s.next 3
    change A (s.v 3) (s.v 4) = 1 at b
    rw [show s.v 4 = s.v 0 from s.period 0,s.h.symm,a] at b
    contradiction
  · exact s.five e
  · subst n
    have f := s.left_two 4
    have g := s.left_one 5
    rw [show 4+2 = 0+6 by decide] at f
    rw [show 5+1 = 0+6 by decide] at g
    have w6 : s.w (0+6) = s.w 0 := by
      unfold w
      rw [s.period,show 0+6+1=0+1+6 by decide,s.period]
    rw [w6] at f g
    have b := (s.trail 2 (s.wb 0) (s.miss_three 0) f).1
    rcases b with l|l
    · have := s.miss_two 0
      exact absurd (this.symm.trans l) (by decide)
    · exact absurd (g.symm.trans l) (by decide)

end LeapsInBounds.Proofs.BookRamseyB3.At43.Tour
