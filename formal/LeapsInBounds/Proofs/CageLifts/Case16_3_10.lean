import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5922710758181,-5576077372836),(-829421744047,-165901428932),(5088612187111,5405499116886)]

private def c0 : Price :=
  ⟨⟨1000000000,[0,0,1],
    [[297803096,376768,-2037,-157],[98843807,-578930,6515,0],[15810078,-132497,1486,0],[]],1146⟩,
    1486,0,1486,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29767910,-38109,487,0],[-9883662,57817,-602,-9],[-1580959,13248,-147,-2],[]],-1145⟩,
    0,0,0,0,0,[]⟩

theorem exclude_16_3_10 : ¬ Excess G 16 3 10 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
