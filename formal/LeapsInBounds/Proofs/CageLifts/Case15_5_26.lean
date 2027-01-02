import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6593308373100,-6568584104409),(-4051064319568,-3981038489428),(-372581854407,-285517555935),(3485459286506,3546911773593),(6400016943339,6419706693408)]

private def c0 : Price :=
  ⟨⟨10000000000000,[0,0,0,0,1],
    [[1048325999139,365670259,72172,504],[448231246789,-69990363,28152,3],[130613636786,-46171663,7539,3],[28055819895,-12733143,8913,3],[3786288144,-1910076,2740,3],[]],65031⟩,
    10290,3,0,1374,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000000000,[0,0,0,0,-1],
    [[-10483165567053,-3653086312,2233874,0],[-4482314378303,699779577,-353402,-587],[-1306141531103,461471946,-274490,-169],[-280557959695,127342962,-79812,-25],[-37862488405,19120094,-12301,-2],[]],-65030⟩,
    0,0,0,0,0,[]⟩

theorem exclude_15_5_26 : ¬ Excess G 15 5 26 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
