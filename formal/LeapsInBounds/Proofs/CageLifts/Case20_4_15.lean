import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7237524226800,-7183922814419),(-3138118504913,-3004483227799),(2288197187424,2414552535489),(6907488783843,6953810267175)]

private def c0 : Price :=
  ⟨⟨1000000000000,[0,1,0,0],
    [[338921822156,-165158675,211690,1307],[-51828655395,-121773773,-139734,0],[-9225509457,16318551,-16846,0],[4453648984,1697877,14156,-28],[]],49054⟩,
    14156,0,0,0,14156,[]⟩

private def c1 : Price :=
  ⟨⟨100000000000,[0,-1,0,0],
    [[-33891882050,16516094,-18596,-116],[5182855915,12177276,13385,-31],[922554197,-1631856,1883,2],[-445365278,-169792,-1439,2],[]],-49053⟩,
    414,2,1561,287,410,[]⟩

theorem exclude_20_4_15 : ¬ Excess G 20 4 15 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
