import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4713014615487,-4669376410890),(-2989237636730,-2869001474605),(-397653168412,-252483009274),(2379443666065,2479808824743),(4499860433758,4531653390832)]

private def c0 : Price :=
  ⟨⟨10000000000,[1,0,0,0,0],
    [[892121862,-3095042,527,576],[-520636846,-443101,-2201,13],[224355796,603342,772,-83],[-73174820,-264321,-1118,13],[19826640,81774,772,8],[]],1997⟩,
    772,13,0,0,0,[]⟩

private theorem pass0 : priceOK 8 5 11 22420 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0,0,0],
    [[-8914650,30771,161,-1],[5206274,4422,13,0],[-2243765,-6006,-27,0],[731768,2639,13,0],[-198227,-822,-4,0],[]],-1995⟩,
    13,0,0,0,0,[]⟩

private theorem pass1 : priceOK 8 5 11 22420 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨1000000000,[0,1,0,0,0],
    [[229616032,531183,518,-3],[-84768916,332581,-1433,-7],[1896516,-147761,204,1],[10537104,14018,204,1],[-5461063,8191,-137,0],[]],5160⟩,
    204,1,0,0,0,[]⟩

private theorem pass2 : priceOK 8 5 11 22420 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨10000000000,[0,-1,0,0,0],
    [[-2295662950,-5309225,2418,251],[847669890,-3325764,12707,0],[-18967547,1477267,-2295,0],[-105370849,-140313,-2006,0],[54611692,-81731,1455,-2],[]],-5158⟩,
    1457,0,0,1875,0,[]⟩

private theorem pass3 : priceOK 8 5 11 22420 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨1000000000,[0,0,1,0,0],
    [[297295035,-162721,1793,-21],[-11240775,-573437,356,0],[-41005485,38645,-692,-8],[4451705,40922,89,-3],[6593879,-3776,166,0],[]],6648⟩,
    166,0,0,32,0,[]⟩

private theorem pass4 : priceOK 8 5 11 22420 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨10000000000,[0,0,-1,0,0],
    [[-2971790316,1593818,38125,12],[112403651,5732185,-4233,-68],[409980744,-382602,65,6],[-44506165,-409681,65,6],[-65925375,37045,-452,-1],[]],-6645⟩,
    65,6,0,0,0,[]⟩

private theorem pass5 : priceOK 8 5 11 22420 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨1000000000,[0,0,0,1,0],
    [[262080401,-224249,3188,-11],[79038387,350724,1026,-1],[-10652431,101130,-334,0],[-15639536,-9209,-164,0],[-4559037,-8715,-13,0],[]],5894⟩,
    6,0,0,170,0,[]⟩

private theorem pass6 : priceOK 8 5 11 22420 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨10000000000,[0,0,0,-1,0],
    [[-2620142247,2260091,-1171,-137],[-790390388,-3510084,-11090,0],[106482890,-1014491,-521,0],[156400876,92361,2111,-14],[45597776,87548,795,-4],[]],-5892⟩,
    2111,0,0,0,0,[]⟩

private theorem pass7 : priceOK 8 5 11 22420 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨100000000,[0,0,0,0,1],
    [[12200358,16536,26,1],[6903388,-6592,14,0],[2731848,-5243,7,0],[796926,-1930,8,0],[144493,-387,3,0],[]],2726⟩,
    9,0,0,1,0,[]⟩

private theorem pass8 : priceOK 8 5 11 22420 1000000000000 w c8 = true := by decide +kernel

private def c9 : Price :=
  ⟨⟨100000000,[0,0,0,0,-1],
    [[-12192399,-16508,55,0],[-6903427,6589,-18,0],[-2731954,5239,-16,0],[-796913,1930,-6,0],[-144475,388,-1,0],[]],-2724⟩,
    0,0,0,0,0,[]⟩

private theorem pass9 : priceOK 8 5 11 22420 1000000000000 w c9 = true := by decide +kernel

private def c10 : Price :=
  ⟨⟨10000000000,[-1,1,0,1,0],
    [[4024411724,6126804,23254,-218],[463337611,7276512,-1343,-70],[-311888952,-1063947,286,0],[22146162,311731,1123,0],[-120031573,-87756,-2619,-4],[]],9056⟩,
    1123,0,0,0,0,[]⟩

private theorem pass10 : priceOK 8 5 11 22420 1000000000000 w c10 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10].map Price.base).map fun c => (c.w,c.limit))
      [(1996,1996),(5159,5159),(6646,6647),(5893,5893),(2725,2725)] 22419 [] = true := by decide +kernel

theorem exclude_8_5_11 : ¬ Excess G 8 5 11 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10]
    [(1996,1996),(5159,5159),(6646,6647),(5893,5893),(2725,2725)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
