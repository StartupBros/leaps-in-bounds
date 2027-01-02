import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4644075214565,-4411964573046),(-714122823003,-274736500340),(3918811714902,4126087396051)]

private def c0 : Price :=
  ⟨⟨1000000,[1,0,0],
    [[232213,-1868,-48,4],[-102328,-1327,-36,0],[28994,614,18,0],[]],211⟩,
    18,0,18,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨10000000,[-1,0,0],
    [[-2313992,18737,531,-18],[1023145,13239,344,-10],[-289907,-6133,-173,5],[]],-210⟩,
    40,5,0,38,0,[]⟩

theorem exclude_10_3_4 : ¬ Excess G 10 3 4 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
