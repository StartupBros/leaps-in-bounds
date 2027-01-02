import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4670560114641,-4379893738320),(-770204548927,-220122876163),(3890682990802,4150098287250)]

private def c0 : Price :=
  ⟨⟨1000000,[1,0,0],
    [[231782,-1865,-47,4],[-102373,-1332,-37,0],[29015,616,18,0],[]],211⟩,
    18,0,18,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨10000000,[-1,0,0],
    [[-2311642,18786,543,-19],[1023483,13253,343,-9],[-290082,-6143,-174,5],[]],-210⟩,
    39,5,0,38,0,[]⟩

theorem exclude_10_3_5 : ¬ Excess G 10 3 5 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
