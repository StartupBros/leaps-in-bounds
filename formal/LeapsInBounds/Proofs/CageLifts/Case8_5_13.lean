import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4716792764931,-4665202335622),(-3000000000002,-2857843516594),(-410976047246,-239342937692),(2370092104075,2488738105929),(4496874222840,4534453169244)]

private def c0 : Price :=
  ⟨⟨10000000000,[0,0,0,0,1],
    [[1219912684,1654056,2767,76],[690341288,-659257,1402,2],[273186177,-524454,656,2],[79694107,-192985,749,2],[14449954,-38696,299,2],[]],2726⟩,
    844,2,0,93,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000000,[0,0,0,0,-1],
    [[-12195985016,-16508957,55093,0],[-6903460305,6588743,-17689,-167],[-2731985940,5239603,-16186,-99],[-796925003,1930507,-6257,-35],[-144477369,387833,-1287,-7],[]],-2725⟩,
    0,0,0,0,0,[]⟩

theorem exclude_8_5_13 : ¬ Excess G 8 5 13 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
