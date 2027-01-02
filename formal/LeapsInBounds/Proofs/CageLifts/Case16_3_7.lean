import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5874778747895,-5632660943847),(-728530525012,-264946721253),(5139725469145,5361191468861)]

private def c0 : Price :=
  ⟨⟨100000000,[0,0,1],
    [[29780547,38018,-341,-24],[9882188,-57777,638,1],[1580564,-13236,152,1],[]],1145⟩,
    152,1,152,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨10000000,[0,0,-1],
    [[-2976128,-3809,47,0],[-988186,5776,-60,-1],[-158051,1323,-15,0],[]],-1144⟩,
    0,0,0,0,0,[]⟩

theorem exclude_16_3_7 : ¬ Excess G 16 3 7 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
