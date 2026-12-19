module

public import LeapsInBounds.Proofs.BookRamseyB3.Outside43

@[expose] public section

/-! A page opposite x is adjacent to no second consecutive pair
in the link. Otherwise both endpoints would see its missed vertex. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

theorem Tile.extra_hit (f : Tile A x i j) (h : Avoiding 2 19 A)
    (o : Other A i j x p) (du : deg A u = 14) (ui : u ≠ i) (uj : u ≠ j)
    (xu : A x u = 1) (pu : A p u = 1) (xv : A x v = 1) (pv : A p v = 1)
    (uv : A u v = 1) :
    ∃ z, (Out A i j x z ∧ A p z = 0) ∧ A u z = 1 := by
  by_contra! fail
  have bp := (f.rot.opposite h o).1
  have nx : x ≠ v := red_ne h xv
  have np : p ≠ v := red_ne h pv
  have ij := (h.symm i x).trans f.face.ij
  have d (z : V) : A u z + (if z=x then 1 else 0) + (if z=p then 1 else 0) +
      (if z=v then 1 else 0) ≤
      A u z * A x z + A u z * A i z + A u z * A j z + A u z * A p z := by
    by_cases a : z=x
    · subst z
      norm_num [o.ne,nx,h.symm u x,h.symm p x,h.loopless,f.face.ki,ij,xu,bp]
    by_cases b : z=p
    · subst z
      norm_num [o.ne.symm,np,h.symm u p,h.loopless,o.xp,o.ip,pu,bp]
    by_cases c : z=v
    · subst z
      simp only [ite_eq_right a,ite_eq_right b,xv,pv,uv]
      have := h.binary i v
      have := h.binary j v
      omega
    simp only [ite_eq_right a,ite_eq_right b,ite_eq_right c,add_zero]
    rcases h.binary u z with e|e
    · simp [e]
    have m : A i z ≠ 0 ∨ A j z ≠ 0 ∨ A x z ≠ 0 ∨ A p z ≠ 0 := by
      by_contra! bad
      exact fail z ⟨⟨bad.1,bad.2.1,bad.2.2.1⟩,bad.2.2.2⟩ e
    simp only [e,one_mul]
    have := h.binary x z
    have := h.binary i z
    have := h.binary j z
    have := h.binary p z
    omega
  have r := sum_le_sum (s:=univ) fun z _ => d z
  have ueq : (∑ z, A u z) = deg A u := rfl
  simp only [sum_add_distrib,sum_ite_eq',ite_true,mem_univ,← Diamond.cross h,ueq,du] at r
  have := h.red_cap u x ((h.symm _ _).trans xu)
  have := h.red_cap u p ((h.symm _ _).trans pu)
  have := cap h du f.y ui
  have := cap h du f.z uj
  omega

theorem Tile.no_second (f : Tile A x i j) (h : Avoiding 2 19 A)
    (o : Other A i j x p) (du : deg A u = 14) (dv : deg A v = 14)
    (ui : u ≠ i) (uj : u ≠ j) (vi : v ≠ i) (vj : v ≠ j)
    (xu : A x u = 1) (pu : A p u = 1) (xv : A x v = 1) (pv : A p v = 1)
    (uv : A u v = 1) : False := by
  obtain ⟨a,oa,ua⟩ := f.extra_hit h o du ui uj xu pu xv pv uv
  obtain ⟨b,ob,vb⟩ := f.extra_hit h o dv vi vj xv pv xu pu ((h.symm _ _).trans uv)
  obtain ⟨_,_,eq⟩ := f.rot.unique_miss h o
  have ab := (eq a oa).trans (eq b ob).symm
  subst b
  rcases two_only h uv ((h.symm _ _).trans xu) ((h.symm _ _).trans xv)
      ((h.symm _ _).trans pu) ((h.symm _ _).trans pv) o.ne ua vb with e|e
  · have r := oa.1.2.1
    rw [e,f.face.ki] at r
    contradiction
  · have r := oa.1.1
    rw [e,o.xp] at r
    contradiction

namespace Tour
variable {n : ℕ} (s : Tour A x n)

theorem once (k t : ℕ) (lo : 2 ≤ t) (hi : t+1 < n) (e : A (s.w k) (s.v (k+t)) = 1) :
    A (s.w k) (s.v (k+t+1)) = 0 := by
  apply (s.h.binary _ _).resolve_right
  intro b
  exact (s.face k).no_second s.h (s.ws k) (s.val (k+t)) (s.val (k+(t+1)))
    (s.distinct k (a:=t) (b:=0) (by omega) (by omega) (by omega))
    (s.distinct k (a:=t) (b:=1) (by omega) (by omega) (by omega))
    (s.distinct k (a:=t+1) (b:=0) (by omega) (by omega) (by omega))
    (s.distinct k (a:=t+1) (b:=1) (by omega) (by omega) (by omega))
    (s.start _) e (s.start _) b (s.next (k+t))

theorem fifth (k : ℕ) (a : s.mark k) : A (s.w k) (s.v (k+5)) = 1 :=
  (s.trail (k+2) (s.wb k) (s.miss_three k) a).1.resolve_left (by rw [s.miss_two]; decide)

end Tour
namespace Tour
variable {n : ℕ} (s : Tour A x n)

theorem wperiod (k : ℕ) : s.w (k+n) = s.w k := by
  unfold w
  rw [s.period,show k+n+1=k+1+n by omega,s.period]

theorem mperiod (k : ℕ) : s.mark (k+n) ↔ s.mark k := by
  unfold mark
  rw [s.wperiod,show k+n+4=k+4+n by omega,s.period]

theorem atLeastTen (k : ℕ) (hn : 7 ≤ n) (a : s.mark k) (b : s.mark (k+1)) : 10 ≤ n := by
  by_contra! low
  rcases (show n=7 ∨ n=8 ∨ n=9 by omega) with r|r|r
  · have t := s.left_two (k+5)
    rw [show k+5+2=k+n by omega,s.wperiod,s.fifth k a] at t
    contradiction
  · have u := (s.h.binary _ _).resolve_left (show A (s.w (k+2)) (s.v (k+2+4)) ≠ 0 from
        s.noTwo k hn a)
    have t := s.once (k+2) 4 (by decide) (by omega) u
    have e : s.mark (k+7) := by
      rw [s.paired,show k+7+3=k+2+n by omega,s.wperiod]
      exact t
    apply s.noTwo (k+7) hn e
    rw [show k+7+2=k+1+n by omega,s.mperiod]
    exact b
  · have t := s.once k 5 (by decide) (by omega) (s.fifth k a)
    have e : s.mark (k+6) := by
      rw [s.paired,show k+6+3=k+n by omega,s.wperiod]
      exact t
    apply s.noThree (k+6) hn e
    rw [show k+6+3=k+n by omega,s.mperiod]
    exact a

end Tour

end LeapsInBounds.Proofs.BookRamseyB3.At43
