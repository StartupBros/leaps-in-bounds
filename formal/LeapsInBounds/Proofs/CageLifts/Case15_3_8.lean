import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5715381219091,-5418301209314),(-780942973897,-213010413503),(4928391632592,5199244183213)]

private def c0 : Price :=
  ⟨⟨1000000,[0,0,1],
    [[300063,403,-4,0],[102552,-664,8,0],[16903,-157,2,0],[]],947⟩,
    2,0,2,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29986100,-40482,559,0],[-10254579,66379,-766,-12],[-1690239,15652,-192,-3],[]],-946⟩,
    0,0,0,0,0,[]⟩

theorem exclude_15_3_8 : ¬ Excess G 15 3 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
