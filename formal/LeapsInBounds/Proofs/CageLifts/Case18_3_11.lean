import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6270014243909,-5934305073053),(-819969306585,-175721993036),(5445736236942,5754274379641)]

private def c0 : Price :=
  ⟨⟨100000000,[1,0,0],
    [[23137621,-74229,-656,-4],[-7773700,-39282,-360,0],[1522154,12218,137,-2],[]],1279⟩,
    137,0,137,0,0,[]⟩

private theorem pass0 : priceOK 18 3 11 5538 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0],
    [[-23120226,74230,818,-11],[7774065,39226,387,-4],[-1522076,-12219,-131,1],[]],-1277⟩,
    23,1,0,23,0,[]⟩

private theorem pass1 : priceOK 18 3 11 5538 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨1000000000,[0,1,0],
    [[474553247,403619,11421,-73],[-14704302,841748,-67,-81],[-29218543,-24487,-2231,5],[]],2637⟩,
    0,5,0,0,0,[]⟩

private theorem pass2 : priceOK 18 3 11 5538 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨100000000,[0,-1,0],
    [[-47445408,-40471,-867,-20],[1471279,-84262,69,0],[2921988,2440,233,-2],[]],-2635⟩,
    233,0,233,0,0,[]⟩

private theorem pass3 : priceOK 18 3 11 5538 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨10000000,[0,0,1],
    [[2943564,3368,-16,-1],[924491,-4497,42,0],[139979,-977,9,0],[]],1624⟩,
    9,0,9,0,0,[]⟩

private theorem pass4 : priceOK 18 3 11 5538 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29409499,-33875,356,0],[-9244478,44952,-392,-5],[-1399771,9774,-91,-1],[]],-1622⟩,
    0,0,0,0,0,[]⟩

private theorem pass5 : priceOK 18 3 11 5538 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨1000000000,[-3,-2,0],
    [[-1642957418,1418912,1642,-163],[262631889,-506610,11855,34],[12774704,-317645,517,34],[]],-9106⟩,
    1135,34,826,309,0,[]⟩

private theorem pass6 : priceOK 18 3 11 5538 1000000000000 w c6 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6].map Price.base).map fun c => (c.w,c.limit))
      [(1278,1278),(2636,2636),(1623,1623)] 5537 [] = true := by decide +kernel

theorem exclude_18_3_11 : ¬ Excess G 18 3 11 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6]
    [(1278,1278),(2636,2636),(1623,1623)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
