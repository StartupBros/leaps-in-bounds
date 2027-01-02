import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5339111623398,-5224181843136),(-2476085533180,-2194964819079),(1488142631571,1748551182456),(4951716193859,5045933810905)]

private def c0 : Price :=
  ⟨⟨10000000000,[1,0,0,0],
    [[1347224771,4884541,-26908,319],[-651671901,1436350,-8022,0],[204805557,-909821,5765,0],[-47820893,266239,-2098,-31],[]],1653⟩,
    5765,0,0,0,0,[]⟩

private theorem pass0 : priceOK 11 4 12 12234 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0,0],
    [[-13466893,-48989,372,6],[6516605,-14347,70,-1],[-2048047,9097,-57,0],[478171,-2658,18,0],[]],-1651⟩,
    25,0,0,5,0,[]⟩

private theorem pass1 : priceOK 11 4 12 12234 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨10000000000,[0,1,0,0],
    [[3284906708,-6165398,31961,650],[-687315392,-5821521,-24068,0],[-156271213,1184873,-3205,0],[116953570,136403,4754,-31],[]],4009⟩,
    4754,0,0,0,0,[]⟩

private theorem pass2 : priceOK 11 4 12 12234 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨100000000,[0,-1,0,0],
    [[-32840134,61444,-153,5],[6872902,58251,219,-3],[1562759,-11854,36,0],[-1169564,-1361,-50,0],[]],-4006⟩,
    70,0,0,17,0,[]⟩

private theorem pass3 : priceOK 11 4 12 12234 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨1000000000,[0,0,1,0],
    [[356461488,-139695,2326,-2],[51534203,611646,2229,-28],[-28387324,54793,-634,-1],[-10836317,-23916,-390,2],[]],4375⟩,
    0,2,0,248,0,[]⟩

private theorem pass4 : priceOK 11 4 12 12234 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨1000000000,[0,0,-1,0],
    [[-356374301,139681,-615,2],[-51534688,-611293,-2268,3],[28386088,-54835,528,3],[10836368,23839,394,3],[]],-4373⟩,
    528,3,0,0,0,[]⟩

private theorem pass5 : priceOK 11 4 12 12234 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨1000000000,[0,0,0,1],
    [[180444798,265773,-1124,14],[82362355,-172845,785,1],[23534366,-82359,413,1],[3922698,-16306,94,1],[]],2200⟩,
    481,1,0,34,0,[]⟩

private theorem pass6 : priceOK 11 4 12 12234 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨10000000000,[0,0,0,-1],
    [[-1803461347,-2661385,14633,0],[-823624244,1729018,-7926,-80],[-235343920,823820,-4156,-34],[-39225915,162958,-853,-7],[]],-2198⟩,
    0,0,0,0,0,[]⟩

private theorem pass7 : priceOK 11 4 12 12234 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨100000000000,[-2,-1,-2,0],
    [[-131075931384,-8447451,61573,1233],[9599646686,-92815349,-59280,0],[3144221923,-4629578,54750,0],[1954069771,-1896238,65758,-235],[]],-16060⟩,
    65758,0,0,0,0,[]⟩

private theorem pass8 : priceOK 11 4 12 12234 1000000000000 w c8 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8].map Price.base).map fun c => (c.w,c.limit))
      [(1652,1652),(4007,4008),(4374,4374),(2199,2199)] 12233 [] = true := by decide +kernel

theorem exclude_11_4_12 : ¬ Excess G 11 4 12 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8]
    [(1652,1652),(4007,4008),(4374,4374),(2199,2199)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
