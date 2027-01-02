import LeapsInBounds.Proofs.Reach.Routes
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

variable (h : DefE G (d+1) (m+3) e)
include h

lemma except_one (near : Near G m x v) :
    ∃ t ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, y ≠ t → Far G m x y := by
  have a := sum_neighbours h.regular x v m
  rw [near.1, near.2, mul_zero, add_zero] at a
  obtain ⟨t,ht,k⟩ := exists_ne_zero_of_sum_ne_zero (a.trans_ne one_ne_zero)
  refine ⟨t,ht,fun y hy ne => ?_⟩
  have sub : ({y,t} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h'
    · exact hy
    · exact (mem_singleton.mp h').symm ▸ ht
  have i := sum_le_sum_of_subset (f := fun w => mult (G := G) x (m+1) w) sub
  rw [sum_pair ne, a] at i
  unfold Far
  omega

lemma natural (near : Near G m x v) (vy : G.Adj v y) (xy : Far G m x y) :
    ∃ u ∈ via G m x y, ¬ Far G m u v := by
  have a := sum_neighbours h.regular x v m
  rw [near.1, near.2, mul_zero, add_zero, ← mult_commute h.regular] at a
  obtain ⟨u,hu,k⟩ := exists_ne_zero_of_sum_ne_zero (a.trans_ne one_ne_zero)
  have xu := (G.mem_neighborFinset _ _).mp hu
  have z := close xy xu
  refine ⟨u, mem_via.mpr ⟨xu, ?_, z⟩, k⟩
  have i := mult_le_nbr u (m+1) vy
  have j := unique h u y
  change mult (G := G) u (m+1) v ≤ mult (G := G) u (m+2) y at i
  omega

end Pairs
end
end LeapsInBounds.Proofs.Reach
