import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7061702695112,-6984048283943),(-3096263278684,-2902923726948),(2188503559176,2371032197996),(6709279364630,6776122862884)]

private def c0 : Price :=
  ⟨⟨100000000000,[1,0,0,0],
    [[13256142202,15201138,-27706,110],[-4910652935,3256731,-5689,0],[1168889254,-1568055,3090,0],[-194058280,322898,-721,-3],[]],15566⟩,
    3090,0,0,0,0,[]⟩

private theorem pass0 : priceOK 19 4 20 117346 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000000,[-1,0,0,0],
    [[-13255135920,-15205361,31800,102],[4910653775,-3256703,5726,1],[-1168890859,1568132,-3171,-5],[194057520,-322861,683,1],[]],-15563⟩,
    966,1,0,280,0,[]⟩

private theorem pass1 : priceOK 19 4 20 117346 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨100000000000,[0,1,0,0],
    [[33817628003,-18473815,27645,178],[-5314369491,-13903245,-18025,0],[-966225101,1927951,-2083,0],[483129706,203031,1895,-4],[]],39659⟩,
    1895,0,0,0,0,[]⟩

private theorem pass2 : priceOK 19 4 20 117346 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨100000000000,[0,-1,0,0],
    [[-33816412621,18466874,-20235,110],[5314349555,13904273,16994,-87],[966228804,-1928155,2261,3],[-483129833,-203031,-1902,3],[]],-39655⟩,
    3819,3,0,775,0,[]⟩

private theorem pass3 : priceOK 19 4 20 117346 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨1000000000000,[0,0,1,0],
    [[363771900674,-67174587,239568,23],[43422561906,144536544,174298,-665],[-14962627802,10869918,-32372,-20],[-4561381982,-3029307,-16173,23],[]],42719⟩,
    0,23,0,10253,0,[]⟩

private theorem pass4 : priceOK 19 4 20 117346 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨100000000000,[0,0,-1,0],
    [[-36376644759,6716625,-15015,27],[-4342261004,-14452583,-17666,4],[1496256794,-1087018,2937,4],[456138535,302817,1634,4],[]],-42717⟩,
    2937,4,0,0,0,[]⟩

private theorem pass5 : priceOK 19 4 20 117346 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨1000000000000,[0,0,0,1],
    [[165503558888,99817101,-148924,567],[58827536151,-38065689,56165,15],[12936010055,-14470239,23416,15],[1670658638,-2229484,3966,15],[]],19406⟩,
    26864,15,0,1724,0,[]⟩

private theorem pass6 : priceOK 19 4 20 117346 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨100000000000,[0,0,0,-1],
    [[-16549682549,-9982926,17156,0],[-5882760581,3806536,-5965,-1],[-1293601066,1447122,-2345,-7],[-167065697,222926,-388,0],[]],-19404⟩,
    0,0,0,0,0,[]⟩

private theorem pass7 : priceOK 19 4 20 117346 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨100000000000,[2,1,1,0],
    [[96705634080,5219808,-13235,29],[-10793412311,7063544,-11594,-16],[-124711112,-121067,779,0],[-361123557,545817,-1088,-3],[]],113505⟩,
    779,0,0,0,0,[]⟩

private theorem pass8 : priceOK 19 4 20 117346 1000000000000 w c8 = true := by decide +kernel

private def c9 : Price :=
  ⟨⟨10000000000000,[-30,-17,-25,0],
    [[-188198563646682,2574413427,-2193610,22091],[12910738591080,-22269649282,3522843,0],[1876581578381,-1291440637,2794078,0],[901196925310,-556397158,2832434,-1424],[]],-2209056⟩,
    2870791,0,0,38356,0,[]⟩

private theorem pass9 : priceOK 19 4 20 117346 1000000000000 w c9 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8,c9].map Price.base).map fun c => (c.w,c.limit))
      [(15564,15565),(39656,39658),(42718,42718),(19405,19405)] 117345 [] = true := by decide +kernel

theorem exclude_19_4_20 : ¬ Excess G 19 4 20 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
    [(15564,15565),(39656,39658),(42718,42718),(19405,19405)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
