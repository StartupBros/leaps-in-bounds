import LeapsInBounds.Proofs.Reach.Base
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d m : ℕ} {x y z a b c v w : V}


namespace Pairs
variable {e : ℕ} {u : V}

lemma mult_succ (x v : V) (j : ℕ) : mult (G := G) x (j+1) v =
    mult (G := G) x j v + walkNum G (j+1) x v := by
  rw [mult_eq_sum_walkNum, mult_eq_sum_walkNum, sum_range_succ]

/-- Exact relation between two concentric balls and the sum over a neighbourhood. -/
lemma sum_neighbours (reg : G.IsRegularOfDegree (d+1)) (x v : V) (j : ℕ) :
    ∑ y ∈ G.neighborFinset v, mult (G := G) x (j+1) y =
      mult (G := G) x (j+2) v + d * mult (G := G) x j v := by
  induction j with
  | zero =>
    simp only [mult_eq_sum_walkNum, sum_range_succ, sum_range_zero, zero_add, sum_add_distrib]
    rw [sum_walkNum_zero, sum_walkNum_succ reg 0]
    simp only [ite_true]; ring
  | succ j ih =>
    rw [sum_congr rfl fun y _ => mult_succ (G := G) x y (j+1), sum_add_distrib,
      ih, sum_walkNum_succ reg, mult_succ x v (j+2), mult_succ x v j]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    ring

variable (G) in
def Near (m : ℕ) (x v : V) :=
  mult (G := G) x (m+2) v = 1 ∧ mult (G := G) x m v = 0

variable (G) in
def Far (m : ℕ) (x v : V) := mult (G := G) x (m+1) v = 0

instance nearDec (x v : V) : Decidable (Near G m x v) := by unfold Near; infer_instance
instance farDec (x v : V) : Decidable (Far G m x v) := by unfold Far; infer_instance

variable (G) in
def via (m : ℕ) (u v : V) := (G.neighborFinset u).filter (fun x => Near G m x v)

lemma near_symm (p : Near G m x v) : Near G m v x := by
  unfold Near at *
  rw [mult_symm (G := G) (m+2),mult_symm (G := G) m]
  exact p

lemma far_symm (p : Far G m x v) : Far G m v x := by
  unfold Far at *
  rw [mult_symm]; exact p

lemma mem_via : x ∈ via G m u v ↔ G.Adj u x ∧ Near G m x v := by simp [via]

variable (h : DefE G (d+1) (m+3) e)
include h

lemma unique (x v : V) : mult (G := G) x (m+2) v ≤ 1 := by
  unfold mult
  refine card_le_one.mpr fun l hl l' hl' => ?_
  obtain ⟨a,b⟩ := mem_filter.mp hl
  obtain ⟨c,g⟩ := mem_filter.mp hl'
  exact h.unique x a c (b.trans g.symm)

lemma off (k : defect G (m+3) u v ≠ 0) : Far G m u v := by
  unfold Far
  by_contra ne
  obtain ⟨U,hU⟩ := card_ne_zero.mp ne
  obtain ⟨hU,eU⟩ := mem_filter.mp hU
  obtain ⟨i,hi,mU⟩ := mem_biUnion.mp hU
  rw [mem_range] at hi
  have two : 1 < mult (G := G) u (m+3) v := by rw [h.mult_eq_defect_add_one]; omega
  obtain ⟨W, hW, alt⟩ := exists_mem_ne two U
  obtain ⟨hW, eW⟩ := mem_filter.mp hW
  obtain ⟨j, hj, mW⟩ := mem_biUnion.mp hW
  rw [mem_range] at hj
  have := h.toGir.two_mul_sub_one_le_add mU mW (eU.trans eW.symm) (Ne.symm alt)
  omega

omit h in
lemma close (uv : Far G m u v) (ux : G.Adj u x) : mult (G := G) x m v = 0 := by
  have p := mult_le_nbr v m ux.symm
  rw [mult_symm m, mult_symm (m+1)] at p
  exact Nat.eq_zero_of_le_zero (p.trans_eq uv)

lemma via_size (uv : Far G m u v) : #(via G m u v) = defect G (m+3) u v + 1 := by
  have c : #(via G m u v) = ∑ _x ∈ via G m u v, (1 : ℕ) := by simp
  rw [c, via, sum_filter, ← h.mult_eq_defect_add_one]
  have s := sum_neighbours h.regular u v (m+1)
  rw [← mult_commute h.regular, show mult (G := G) u (m+1) v = 0 from uv,mul_zero,add_zero] at s
  refine Eq.trans ?_ s
  refine sum_congr rfl fun x hx => ?_
  have z := close (m := m) uv ((G.mem_neighborFinset _ _).mp hx)
  have p := unique h x v
  change (if Near G m x v then 1 else 0) = mult (G := G) x (m+2) v
  unfold Near
  split_ifs <;> omega

end Pairs
end
end LeapsInBounds.Proofs.Reach
