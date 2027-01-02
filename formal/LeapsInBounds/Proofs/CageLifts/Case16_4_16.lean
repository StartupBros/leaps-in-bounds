import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6467890741971,-6385740043951),(-2874077281494,-2670556406399),(1957665282687,2148783635599),(6111033689846,6180781865684)]

private def c0 : Price :=
  ⟨⟨100000000000,[1,0,0,0],
    [[13298127155,21884065,-57046,314],[-5358784174,5148938,-12962,0],[1392610338,-2707764,7704,0],[-256588669,620411,-2030,-13],[]],7704⟩,
    7704,0,0,0,0,[]⟩

private theorem pass0 : priceOK 16 4 16 57873 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000000,[-1,0,0,0],
    [[-13297178631,-21895929,66729,309],[5358786458,-5148915,13090,5],[-1392614060,2708039,-7940,-17],[256586657,-620260,1904,5],[]],-7702⟩,
    2650,5,0,746,0,[]⟩

private theorem pass1 : priceOK 16 4 16 57873 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨100000000000,[0,1,0,0],
    [[33546953452,-26909025,58124,548],[-5774274542,-21717772,-40197,0],[-1126781271,3385150,-4973,0],[635635541,369395,5164,-16],[]],19396⟩,
    5164,0,0,0,0,[]⟩

private theorem pass2 : priceOK 16 4 16 57873 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨100000000000,[0,-1,0,0],
    [[-33545335415,26891340,-41174,273],[5774223020,21722253,36910,-316],[1126790533,-3385760,5536,16],[-635634883,-369445,-5124,16],[]],-19393⟩,
    9458,16,0,1961,0,[]⟩

private theorem pass3 : priceOK 16 4 16 57873 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨10000000000,[0,0,1,0],
    [[3622134493,-868649,4863,1],[461282679,2264903,3865,-21],[-182296005,180608,-813,-1],[-59694331,-57552,-435,1],[]],20987⟩,
    1,1,0,276,0,[]⟩

private theorem pass4 : priceOK 16 4 16 57873 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨10000000000,[0,0,-1,0],
    [[-3621797821,868523,-2774,6],[-461283572,-2264569,-3920,1],[182294662,-180625,728,1],[59694403,57508,439,1],[]],-20984⟩,
    728,1,0,0,0,[]⟩

private theorem pass5 : priceOK 16 4 16 57873 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨10000000000,[0,0,0,1],
    [[1693746067,1369027,-2890,14],[652020296,-607747,1263,0],[155713665,-248383,574,1],[21789420,-41410,107,1],[]],9790⟩,
    661,1,0,43,0,[]⟩

private theorem pass6 : priceOK 16 4 16 57873 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨100000000000,[0,0,0,-1],
    [[-16935624824,-13695313,33560,0],[-6520204681,6077880,-12772,-65],[-1557136713,2483933,-5751,-23],[-217892942,414019,-994,-4],[]],-9788⟩,
    0,0,0,0,0,[]⟩

private theorem pass7 : priceOK 16 4 16 57873 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨100000000000,[-2,-1,-2,0],
    [[-132580567739,479793,-4244,50],[7266180039,-33875114,-12036,0],[1987499093,-1582811,6914,0],[1071422999,-458702,7244,-12],[]],-76771⟩,
    7244,0,0,0,0,[]⟩

private theorem pass8 : priceOK 16 4 16 57873 1000000000000 w c8 = true := by decide +kernel

private def c9 : Price :=
  ⟨⟨100000000000,[-1,-1,1,0],
    [[-10623849696,-3671476,70067,-421],[15745850498,39218654,89539,-331],[-2088784420,1127975,-10589,14],[-975991790,-1564913,-7584,14],[]],-6111⟩,
    1927,14,0,6258,0,[]⟩

private theorem pass9 : priceOK 16 4 16 57873 1000000000000 w c9 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8,c9].map Price.base).map fun c => (c.w,c.limit))
      [(7703,7703),(19394,19395),(20985,20986),(9789,9789)] 57872 [] = true := by decide +kernel

theorem exclude_16_4_16 : ¬ Excess G 16 4 16 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
    [(7703,7703),(19394,19395),(20985,20986),(9789,9789)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
