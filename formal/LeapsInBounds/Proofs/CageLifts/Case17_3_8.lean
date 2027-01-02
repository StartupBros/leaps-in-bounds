import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6061491969131,-5802231652343),(-745580332592,-248549306638),(5310041275766,5547811984937)]

private def c0 : Price :=
  ⟨⟨1000000000,[0,0,1],
    [[295908527,357965,-2911,-183],[95475874,-507715,5119,5],[14845733,-113213,1187,5],[]],1370⟩,
    1187,5,1187,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29576179,-35903,400,0],[-9547261,50745,-481,-6],[-1484526,11318,-114,-1],[]],-1369⟩,
    0,0,0,0,0,[]⟩

theorem exclude_17_3_8 : ¬ Excess G 17 3 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
