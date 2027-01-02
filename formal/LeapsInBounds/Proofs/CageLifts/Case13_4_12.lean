import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5811481209589,-5724702108559),(-2627914755430,-2414368877286),(1703598678457,1902701593925),(5449915270065,5522251408419)]

private def c0 : Price :=
  ⟨⟨10000000000,[0,0,1,0],
    [[3594892913,-1151883,11476,2],[492595454,3916653,10170,-90],[-232457898,333877,-2512,-2],[-82907183,-126093,-1455,5],[]],8832⟩,
    0,5,0,925,0,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000,[0,0,-1,0],
    [[-359468414,115086,-926,-6],[-49259324,-391717,-1007,0],[23246101,-33407,273,0],[8290716,12607,145,-1],[]],-8831⟩,
    145,0,0,0,145,[]⟩

theorem exclude_13_4_12 : ¬ Excess G 13 4 12 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
