import LeapsInBounds.Proofs.ThreeSteps.Short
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

/- Work at x on a short route to v. For each u adjacent to x, keep the last
neighbours of v on the other routes from u, excluding the direct continuation
from x. For any y among these neighbours we can charge at most E(x,y) times. -/

variable (G) in
def choices (x v u : V) :=
  (G.neighborFinset v).filter fun y => Far G u v ∧ Near G y u ∧ Far G x y

variable (G) in
def users (x v y : V) := (G.neighborFinset x).filter fun u => y ∈ choices G x v u

lemma chosen : y ∈ choices G x v u ↔ G.Adj v y ∧ Far G u v ∧ Near G y u ∧ Far G x y := by
  simp [choices]

lemma user : u ∈ users G x v y ↔ G.Adj x u ∧ y ∈ choices G x v u := by
  simp [users]

variable (h : DefE G d 3 e)
include h

lemma demand (near : Near G x v) (u : V) : defect G 3 u v ≤ #(choices G x v u) := by
  by_cases k : defect G 3 u v = 0
  · simp [k]
  have far := off h k
  have rev : Far G v u := ⟨far.1.symm, fun vu => far.2 vu.symm⟩
  obtain ⟨t,_,only⟩ := except_one h near
  have sub : via G v u ⊆ insert t (choices G x v u) := by
    intro y hy
    obtain ⟨vy,p⟩ := mem_via.mp hy
    by_cases yt : y = t
    · exact mem_insert.mpr (.inl yt)
    exact mem_insert.mpr (.inr (chosen.mpr
      ⟨vy,far,p,only y ((G.mem_neighborFinset _ _).mpr vy) yt⟩))
  have := (card_le_card sub).trans (card_insert_le t (choices G x v u))
  rw [via_size h rev, defect_symm 3 v u] at this
  omega

lemma capacity (near : Near G x v) (y : V) : #(users G x v y) ≤ defect G 3 x y := by
  by_cases empty : users G x v y = ∅
  · simp [empty]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨vy,_,_,xy⟩ := chosen.mp (user.mp ha).2
  obtain ⟨t,ht,free⟩ := natural near vy xy
  have sub : users G x v y ⊆ (via G x y).erase t := by
    intro u hu
    obtain ⟨xu,c⟩ := user.mp hu
    obtain ⟨_,uv,yu,_⟩ := chosen.mp c
    have ut : u ≠ t := by rintro rfl; exact free uv
    exact mem_erase.mpr ⟨ut, mem_via.mpr ⟨xu,near_symm yu⟩⟩
  have le := card_le_card sub
  rwa [card_erase_of_mem ht, via_size h xy, Nat.add_sub_cancel] at le

lemma receives (near : Near G x v) (xu : G.Adj x u)
    (hy : y ∈ choices G x v u) : 1 ≤ defect G 3 x y :=
  le_trans (card_pos.mpr ⟨u,user.mpr ⟨xu,hy⟩⟩) (capacity h near y)

/- Each of the alternatives counts all the others as ordered partners. -/
variable (G) in
def others (x v y : V) := ∑ z ∈ (G.neighborFinset v).erase y, defect G 3 x z

variable (G) in
def partner_sum (x v : V) := ∑ y ∈ G.neighborFinset v, defect G 3 x y * others G x v y

lemma lower (near : Near G x v) (xu : G.Adj x u) :
    defect G 3 u v * (defect G 3 u v - 1) ≤ ∑ y ∈ choices G x v u, others G x v y := by
  have cnt := demand h near u
  calc
    _ ≤ #(choices G x v u) * (defect G 3 u v - 1) := Nat.mul_le_mul_right _ cnt
    _ = ∑ _y ∈ choices G x v u, (defect G 3 u v - 1) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun y hy => ?_
      have sub : (choices G x v u).erase y ⊆ (G.neighborFinset v).erase y :=
        erase_subset_erase _ (filter_subset _ _)
      have lo := sum_le_sum (s := (choices G x v u).erase y) (f := fun _ => 1)
        (g := fun z => defect G 3 x z) (fun _ hz => receives h near xu (mem_of_mem_erase hz))
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hy] at lo
      exact (Nat.sub_le_sub_right cnt 1).trans (lo.trans (sum_le_sum_of_subset sub))

lemma partners (near : Near G x v) :
    ∑ u ∈ G.neighborFinset x, defect G 3 u v * (defect G 3 u v - 1) ≤ partner_sum G x v := by
  refine le_trans (sum_le_sum fun u hu => lower h near ((G.mem_neighborFinset _ _).mp hu)) ?_
  unfold choices partner_sum
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  have c := capacity h near y
  unfold users choices at c
  simp only [mem_filter, hy, true_and] at c
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ c

end Pairs
end
end LeapsInBounds.Proofs.ThreeSteps
