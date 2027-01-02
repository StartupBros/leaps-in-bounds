import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4718670994790,-4663101146986),(-3005374056802,-2852246530462),(-417649625554,-232772474645),(2365399971256,2493192382744),(4495374768059,4535847707178)]

private def c0 : Price :=
  ⟨⟨10000000000,[0,0,0,0,1],
    [[1219846820,1654379,2813,76],[690342481,-659328,1388,2],[273186876,-524499,658,2],[79694855,-192987,749,2],[14450258,-38689,299,2],[]],2726⟩,
    842,2,0,91,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000000,[0,0,0,0,-1],
    [[-12195546228,-16509761,55272,0],[-6903476619,6588687,-17611,-167],[-2732001650,5239660,-16160,-99],[-796931133,1930537,-6249,-35],[-144478634,387839,-1286,-7],[]],-2725⟩,
    0,0,0,0,0,[]⟩

theorem exclude_8_5_14 : ¬ Excess G 8 5 14 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
