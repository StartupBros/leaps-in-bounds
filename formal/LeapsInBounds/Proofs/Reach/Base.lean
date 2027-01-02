import LeapsInBounds.Proofs.RegularWindowSmall
import LeapsInBounds.Proofs.RegularWindowCuts
import LeapsInBounds.Proofs.RegularWindowBound
import LeapsInBounds.Proofs.RegularWindowThreeGirth
import LeapsInBounds.Proofs.RegularWindowFast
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

lemma line1 (hxy : G.Adj x y) : [y,x] ∈ nbw G x 1 := by
  exact mem_nbw_succ.mpr ⟨y, [x], rfl, mem_nbw_zero.mpr rfl, hxy, by simp⟩

lemma line2 (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    [z,y,x] ∈ nbw G x 2 :=
  mem_nbw_succ.mpr ⟨z, [y,x], rfl, line1 hxy, hyz, by simp [Ne.symm hxz]⟩


end
end LeapsInBounds.Proofs.Reach
