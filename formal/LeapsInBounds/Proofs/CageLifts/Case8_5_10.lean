import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4711114554527,-4671449510565),(-2983848803084,-2874563090527),(-391003151064,-259053252388),(2384103461690,2475333546369),(4501347249745,4530248104350)]

private def c0 : Price :=
  ⟨⟨1000000000,[1,0,0,0,0],
    [[89218827,-309363,48,60],[-52063462,-44307,-220,1],[22435501,60315,77,-9],[-7317370,-26429,-112,1],[1982587,8179,77,1],[]],1997⟩,
    77,1,0,0,0,[]⟩

private theorem pass0 : priceOK 8 5 10 22419 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0,0,0],
    [[-8914847,30769,160,-1],[5206259,4423,13,0],[-2243739,-6005,-27,0],[731755,2639,13,0],[-198223,-822,-4,0],[]],-1995⟩,
    13,0,0,0,0,[]⟩

private theorem pass1 : priceOK 8 5 10 22419 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨10000000000,[0,1,0,0,0],
    [[2295877004,5310872,4863,-42],[-847674459,3325921,-14263,-70],[18963361,-1477632,2042,5],[105368983,140220,2042,5],[-54609316,81887,-1372,-1],[]],5159⟩,
    2042,5,0,0,0,[]⟩

private theorem pass2 : priceOK 8 5 10 22419 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨100000000,[0,-1,0,0,0],
    [[-22953065,-53095,23,3],[8476584,-33254,128,0],[-189656,14772,-23,0],[-1053688,-1403,-20,0],[546103,-817,15,0],[]],-5157⟩,
    15,0,0,19,0,[]⟩

private theorem pass3 : priceOK 8 5 10 22419 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨1000000000,[0,0,1,0,0],
    [[297266733,-162627,1767,-22],[-11241321,-573355,345,0],[-41004866,38661,-696,-8],[4451592,40925,87,-3],[6593708,-3774,166,0],[]],6647⟩,
    166,0,0,30,0,[]⟩

private theorem pass4 : priceOK 8 5 10 22419 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨10000000000,[0,0,-1,0,0],
    [[-2971921005,1615389,38096,13],[112407500,5731238,-4271,-68],[409980707,-385564,68,6],[-44506202,-409347,68,6],[-65924925,37521,-452,-1],[]],-6645⟩,
    68,6,0,0,0,[]⟩

private theorem pass5 : priceOK 8 5 10 22419 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨100000000,[0,0,0,1,0],
    [[26209114,-22442,319,-1],[7903736,35073,103,0],[-1065210,10115,-33,0],[-1563937,-921,-16,0],[-455902,-872,-1,0],[]],5894⟩,
    1,0,0,17,0,[]⟩

private theorem pass6 : priceOK 8 5 10 22419 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨10000000000,[0,0,0,-1,0],
    [[-2620210594,2260465,-1289,-134],[-790380253,-3509652,-11124,0],[106483007,-1014332,-537,0],[156398666,92385,2109,-14],[45596959,87549,794,-4],[]],-5892⟩,
    2109,0,0,0,0,[]⟩

private theorem pass7 : priceOK 8 5 10 22419 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨100000000,[0,0,0,0,1],
    [[12200974,16533,26,1],[6903376,-6592,15,0],[2731842,-5243,6,0],[796919,-1930,7,0],[144490,-387,3,0],[]],2726⟩,
    9,0,0,1,0,[]⟩

private theorem pass8 : priceOK 8 5 10 22419 1000000000000 w c8 = true := by decide +kernel

private def c9 : Price :=
  ⟨⟨100000000,[0,0,0,0,-1],
    [[-12192841,-16507,55,0],[-6903410,6589,-18,0],[-2731938,5239,-16,0],[-796907,1930,-6,0],[-144474,388,-1,0],[]],-2724⟩,
    0,0,0,0,0,[]⟩

private theorem pass9 : priceOK 8 5 10 22419 1000000000000 w c9 = true := by decide +kernel

private def c10 : Price :=
  ⟨⟨10000000000,[-1,-2,1,2,0],
    [[2730023418,-13686170,42764,256],[3684285419,-4921647,51952,0],[-885326840,4767040,-13921,-5],[-405841997,207963,-5931,0],[64141089,-458307,2547,-7],[]],6120⟩,
    2548,0,0,8234,0,[]⟩

private theorem pass10 : priceOK 8 5 10 22419 1000000000000 w c10 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10].map Price.base).map fun c => (c.w,c.limit))
      [(1996,1996),(5158,5158),(6646,6646),(5893,5893),(2725,2725)] 22418 [] = true := by decide +kernel

theorem exclude_8_5_10 : ¬ Excess G 8 5 10 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10]
    [(1996,1996),(5158,5158),(6646,6646),(5893,5893),(2725,2725)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
