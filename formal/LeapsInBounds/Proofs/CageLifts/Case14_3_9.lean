import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5552685207954,-5191748805037),(-841842850989,-153082809576),(4705768017527,5033591656028)]

private def c0 : Price :=
  ⟨⟨100000000,[2,1,0],
    [[92868164,-153419,-1087,35],[-19421306,11201,-1999,0],[181566,42897,137,-11],[]],2391⟩,
    137,0,137,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[-2,-1,0],
    [[-92856709,153584,1247,-50],[19421195,-11281,1984,1],[-181484,-42891,-129,10],[]],-2390⟩,
    164,10,16,145,0,[]⟩

theorem exclude_14_3_9 : ¬ Excess G 14 3 9 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
