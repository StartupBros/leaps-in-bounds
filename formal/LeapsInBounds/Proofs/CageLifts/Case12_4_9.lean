import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5568200409367,-5493828782267),(-2522026608578,-2339533779511),(1628582173724,1798232742499),(5217622648346,5279152015155)]

private def c0 : Price :=
  ⟨⟨1000000000,[1,0,0,0],
    [[134231879,405353,-2272,-13],[-62220565,112762,-568,-3],[18714098,-68480,386,2],[-4129757,18876,-111,-1],[]],2364⟩,
    97,2,0,0,97,[]⟩

private def c1 : Price :=
  ⟨⟨10000000000,[-1,0,0,0],
    [[-1341941784,-4054542,23365,203],[622203331,-1127176,5421,5],[-187140338,684676,-3792,-15],[41297436,-188729,1095,5],[]],-2363⟩,
    1491,5,0,393,1489,[]⟩

theorem exclude_12_4_9 : ¬ Excess G 12 4 9 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
