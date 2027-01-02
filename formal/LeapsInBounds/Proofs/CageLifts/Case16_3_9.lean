import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5906869099385,-5595151829399),(-795688205799,-198943182034),(5105812281416,5390840035201)]

private def c0 : Price :=
  ⟨⟨10000000,[0,0,1],
    [[2978931,3789,-31,-2],[988364,-5785,65,0],[158089,-1325,15,0],[]],1146⟩,
    15,0,15,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29774300,-38134,476,0],[-9883065,57793,-603,-9],[-1580811,13243,-147,-2],[]],-1145⟩,
    0,0,0,0,0,[]⟩

theorem exclude_16_3_9 : ¬ Excess G 16 3 9 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
