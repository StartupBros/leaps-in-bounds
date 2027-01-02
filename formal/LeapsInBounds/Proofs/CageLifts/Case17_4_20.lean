import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6677847833090,-6584816680831),(-2965691576946,-2734792893444),(2022173601804,2239416829754),(6311091428022,6390467124731)]

private def c0 : Price :=
  ⟨⟨10000000000,[1,0,0,0],
    [[1328207315,1923993,-4328,22],[-519554431,437764,-961,0],[130905519,-223192,554,0],[-23242722,49233,-142,-1],[]],9877⟩,
    554,0,0,0,0,[]⟩

private theorem pass0 : priceOK 17 4 20 74294 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨10000000000,[-1,0,0,0],
    [[-1327949356,-1925039,5357,32],[519552974,-437673,887,-4],[-130905459,223188,-551,0],[23242455,-49219,128,0],[]],-9873⟩,
    182,0,0,47,0,[]⟩

private theorem pass1 : priceOK 17 4 20 74294 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨10000000000,[0,1,0,0],
    [[3364641995,-2356056,4571,36],[-560870240,-1855025,-3050,0],[-106755143,277344,-357,0],[57682635,29909,361,-1],[]],24977⟩,
    361,0,0,0,0,[]⟩

private theorem pass2 : priceOK 17 4 20 74294 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨10000000000,[0,-1,0,0],
    [[-3364368681,2354554,-2932,29],[560867565,1855182,2909,-14],[106755764,-277379,387,0],[-57682867,-29899,-373,0],[]],-24972⟩,
    689,0,0,148,0,[]⟩

private theorem pass3 : priceOK 17 4 20 74294 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨100000000000,[0,0,1,0],
    [[36281603400,-7949143,38005,6],[4518054198,19323371,29184,-142],[-1699696160,1509793,-5875,-4],[-542760438,-458632,-3066,6],[]],26982⟩,
    0,6,0,1946,0,[]⟩

private theorem pass4 : priceOK 17 4 20 74294 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨10000000000,[0,0,-1,0],
    [[-3627964620,794857,-1999,4],[-451806333,-1932106,-2963,1],[169968259,-150991,519,1],[54276114,45835,310,1],[]],-26979⟩,
    519,1,0,0,0,[]⟩

private theorem pass5 : priceOK 17 4 20 74294 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨100000000000,[0,0,0,1],
    [[16793948708,12254049,-22300,112],[6286165488,-5149364,9501,4],[1458197680,-2051656,4154,4],[198358974,-332662,752,4],[]],12464⟩,
    4791,4,0,314,0,[]⟩

private theorem pass6 : priceOK 17 4 20 74294 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨100000000000,[0,0,0,-1],
    [[-16791758472,-12256378,26729,0],[-6286164709,5150086,-9459,-43],[-1458198064,2051872,-4174,-15],[-198357996,332638,-703,-2],[]],-12461⟩,
    0,0,0,0,0,[]⟩

private theorem pass7 : priceOK 17 4 20 74294 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨1000000000000,[2,2,1,0],
    [[1301328871959,-165683466,186293,2120],[-170904211941,-90229386,-500195,0],[-12166947334,25932573,-22211,0],[1460428852,11239370,15808,-133],[]],96681⟩,
    15808,0,0,0,0,[]⟩

private theorem pass8 : priceOK 17 4 20 74294 1000000000000 w c8 = true := by decide +kernel

private def c9 : Price :=
  ⟨⟨100000000000,[1,-1,0,0],
    [[-20363557173,42783981,-71048,599],[413101950,22930778,18018,-217],[2376612853,-5005705,9410,3],[-809252602,193175,-4984,3],[]],-15097⟩,
    10428,3,0,506,0,[]⟩

private theorem pass9 : priceOK 17 4 20 74294 1000000000000 w c9 = true := by decide +kernel

private def c10 : Price :=
  ⟨⟨100000000000,[3,2,1,0],
    [[143413906603,2680091,-27397,77],[-22285965895,-4644683,-59609,0],[92350721,361530,2840,0],[-86380756,1615983,343,-5],[]],106556⟩,
    2840,0,0,0,0,[]⟩

private theorem pass10 : priceOK 17 4 20 74294 1000000000000 w c10 = true := by decide +kernel

private def c11 : Price :=
  ⟨⟨100000000000,[-50,-30,-43,0],
    [[-3233474811898,86030129,-21968,7627],[233760983177,-493286051,89014,113],[39660879760,-36535424,89014,113],[17655164171,-13865984,89014,113],[]],-2403153⟩,
    89014,113,0,0,0,[]⟩

private theorem pass11 : priceOK 17 4 20 74294 1000000000000 w c11 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11].map Price.base).map fun c => (c.w,c.limit))
      [(9874,9876),(24973,24976),(26980,26981),(12462,12463)] 74293 [] = true := by decide +kernel

theorem exclude_17_4_20 : ¬ Excess G 17 4 20 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11]
    [(9874,9876),(24973,24976),(26980,26981),(12462,12463)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
