import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6416348960307,-6128611298870),(-774017029687,-221164010845),(5637512971149,5902628328560)]

private def c0 : Price :=
  ⟨⟨1000000000,[0,0,1],
    [[292655890,319331,-2071,-109],[89669233,-400724,3444,3],[13239094,-85040,756,3],[]],1904⟩,
    756,3,756,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29257328,-31983,304,0],[-8966625,40063,-319,-4],[-1323869,8503,-72,-1],[]],-1903⟩,
    0,0,0,0,0,[]⟩

theorem exclude_19_3_10 : ¬ Excess G 19 3 10 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
