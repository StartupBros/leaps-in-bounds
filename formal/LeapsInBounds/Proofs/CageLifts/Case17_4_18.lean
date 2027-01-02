import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6673377687563,-6589661916426),(-2954243827094,-2746468776695),(2033224785284,2228715665735),(6315190077785,6386621678973)]

private def c0 : Price :=
  ⟨⟨100000000000,[1,0,0,0],
    [[13281537614,19239488,-43962,217],[-5195526034,4377493,-9664,0],[1309044606,-2231852,5566,0],[-232424239,492311,-1409,-8],[]],9876⟩,
    5566,0,0,0,0,[]⟩

private theorem pass0 : priceOK 17 4 18 74292 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨1000000000,[-1,0,0,0],
    [[-132797580,-192498,532,3],[51955142,-43766,90,0],[-13090441,22318,-55,0],[2324221,-4922,13,0],[]],-9873⟩,
    18,0,0,5,0,[]⟩

private theorem pass1 : priceOK 17 4 18 74292 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨10000000000,[0,1,0,0],
    [[3364627675,-2355954,4493,37],[-560863886,-1854943,-3033,0],[-106754550,277342,-363,0],[57681923,29908,362,-1],[]],24976⟩,
    362,0,0,0,0,[]⟩

private theorem pass2 : priceOK 17 4 18 74292 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨100000000000,[0,-1,0,0],
    [[-33644135171,23546147,-31415,221],[5608602831,18551917,28275,-188],[1067552228,-2773816,3996,7],[-576819441,-299072,-3632,7],[]],-24972⟩,
    6855,7,0,1428,0,[]⟩

private theorem pass3 : priceOK 17 4 18 74292 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨1000000000000,[0,0,1,0],
    [[362812282299,-79493844,379078,56],[45179956421,193227580,291730,-1419],[-16996843325,15097904,-58709,-42],[-5427542847,-4586046,-30646,56],[]],26981⟩,
    0,56,0,19449,0,[]⟩

private theorem pass4 : priceOK 17 4 18 74292 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨10000000000,[0,0,-1,0],
    [[-3628022187,794852,-2177,5],[-451800336,-1932046,-2959,1],[169967338,-150989,526,1],[54275487,45833,310,1],[]],-26979⟩,
    526,1,0,0,0,[]⟩

private theorem pass5 : priceOK 17 4 18 74292 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨100000000000,[0,0,0,1],
    [[16793354032,12253831,-22663,109],[6286147065,-5149300,9530,4],[1458189586,-2051628,4166,4],[198357403,-332656,748,4],[]],12463⟩,
    4798,4,0,316,0,[]⟩

private theorem pass6 : priceOK 17 4 18 74292 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨100000000000,[0,0,0,-1],
    [[-16792149852,-12258038,26495,0],[-6286158537,5149845,-10136,-4],[-1458189720,2051683,-4183,-15],[-198357061,332631,-727,-1],[]],-12461⟩,
    0,0,0,0,0,[]⟩

private theorem pass7 : priceOK 17 4 18 74292 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨1000000000000,[1,1,0,0],
    [[469258804452,-43114011,-65539,461],[-108041533905,-141726130,-393827,0],[2415016830,5414451,20693,0],[3443970461,7912632,23231,-122],[]],34849⟩,
    23231,0,0,0,0,[]⟩

private theorem pass8 : priceOK 17 4 18 74292 1000000000000 w c8 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8].map Price.base).map fun c => (c.w,c.limit))
      [(9874,9875),(24973,24975),(26980,26980),(12462,12462)] 74291 [] = true := by decide +kernel

theorem exclude_17_4_18 : ¬ Excess G 17 4 18 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8]
    [(9874,9875),(24973,24975),(26980,26980),(12462,12462)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
