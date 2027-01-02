import LeapsInBounds.Proofs.ThreeSteps.Transport
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} {x y z a b c v w : V}

namespace Pairs
variable {e : ℕ} {u : V}

variable (G) in
def Near (x v : V) := G.Adj x v ∨ walkNum G 2 x v ≠ 0

variable (G) in
def Far (x v : V) := x ≠ v ∧ ¬ G.Adj x v

instance nearDec (x v : V) : Decidable (Near G x v) := by unfold Near; infer_instance
instance farDec (x v : V) : Decidable (Far G x v) := by unfold Far; infer_instance

variable (G) in
def via (u v : V) := (G.neighborFinset u).filter (fun x => Near G x v)

lemma near_symm (p : Near G x v) : Near G v x := by
  rcases p with h | h
  · exact .inl h.symm
  · exact .inr (by rw [walkNum_comm]; exact h)

lemma mem_via : x ∈ via G u v ↔ G.Adj u x ∧ Near G x v := by simp [via]

variable (h : DefE G d 3 e)
include h

lemma off (k : defect G 3 u v ≠ 0) : Far G u v := by
  refine ⟨by rintro rfl; exact k (h.defect_self u), ?_⟩
  intro uv
  have two : 1 < #(roads G u v) := by rw [nroads h]; omega
  obtain ⟨W, hW, ne⟩ := exists_mem_ne two [v,u]
  obtain ⟨hW, eW⟩ := mem_filter.mp hW
  obtain ⟨j, hj, mW⟩ := mem_biUnion.mp hW
  rw [mem_range] at hj
  have := h.toGir.two_mul_sub_one_le_add (line1 uv) mW eW.symm (Ne.symm ne)
  omega

lemma indicator (x v : V) :
    (if Near G x v then 1 else 0) = walkNum G 1 x v + walkNum G 2 x v := by
  have one : walkNum G 2 x v ≤ 1 := by
    have := walk_le_one h (show 2 < 3 by decide) x v
    simp only [walkMat, Matrix.of_apply] at this
    exact_mod_cast this
  rw [walkNum_one]
  unfold Near
  by_cases adj : G.Adj x v
  · have z : walkNum G 2 x v = 0 := by by_contra c; exact dist2 h c adj
    simp [adj,z]
  split_ifs <;> simp_all only [false_or] <;> omega

/-- A nonadjacent pair is joined by exactly one plus its repeat weight
different routes of length at most three, distinguished by their first step. -/
lemma via_size (uv : Far G u v) : #(via G u v) = defect G 3 u v + 1 := by
  have c : #(via G u v) = ∑ _x ∈ via G u v, (1 : ℕ) := by simp
  rw [c, via, sum_filter]
  simp only [indicator h, sum_add_distrib]
  rw [walkNum_commute h.regular, walkNum_commute h.regular 2]
  have p := sum_walkNum_succ h.regular 0 u v
  have q := sum_walkNum_succ h.regular 1 u v
  have a := h.toReg.mult_eq_defect_add_one u v
  rw [mult_eq_sum_walkNum] at a
  simp [sum_range_succ, walkNum_zero, walkNum_one, uv.1, uv.2] at p q a ⊢
  rw [p,q,a]

lemma except_one (near : Near G x v) :
    ∃ t ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, y ≠ t → Far G x y := by
  rcases near with xv | p
  · refine ⟨x, (G.mem_neighborFinset _ _).mpr xv.symm, fun y hy neq => ?_⟩
    exact ⟨neq.symm, triangle h xv ((G.mem_neighborFinset _ _).mp hy)⟩
  obtain ⟨xv,t,xt,tv⟩ := hasMid p
  refine ⟨t, (G.mem_neighborFinset _ _).mpr tv.symm, fun y hy neq => ?_⟩
  have vy := (G.mem_neighborFinset _ _).mp hy
  refine ⟨?_,fun xy => neq (mid_unique h xy vy.symm xt tv xv)⟩
  rintro rfl
  exact dist2 h p vy.symm

omit h in
lemma natural (near : Near G x v) (vy : G.Adj v y) (xy : Far G x y) :
    ∃ u ∈ via G x y, ¬ Far G u v := by
  rcases near with xv | p
  · exact ⟨v, mem_via.mpr ⟨xv,.inl vy⟩, fun bad => bad.1 rfl⟩
  obtain ⟨_,t,xt,tv⟩ := hasMid p
  have ty : t ≠ y := by rintro rfl; exact xy.2 xt
  exact ⟨t, mem_via.mpr ⟨xt,.inr (walk2 tv vy ty)⟩, fun bad => bad.2 tv⟩

end Pairs
end
end LeapsInBounds.Proofs.ThreeSteps
