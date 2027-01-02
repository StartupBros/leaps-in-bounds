import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7244494358183,-7176590449074),(-3155833222317,-2986537211800),(2271168855267,2431239754443),(6901183916948,6959862714716)]

private def c0 : Price :=
  ⟨⟨100000000000,[0,0,0,1],
    [[16446572311,9075303,-12849,16],[5707281590,-3314124,4431,2],[1224428492,-1232629,1816,2],[154389134,-185490,294,1],[]],23801⟩,
    1063,2,614,153,1061,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000000,[0,0,0,-1],
    [[-164462573864,-90764733,139222,0],[-57072844794,33142598,-45781,-45],[-12244289934,12326589,-18414,-26],[-1543888693,1854765,-2809,-8],[]],-23800⟩,
    0,0,0,0,0,[]⟩

theorem exclude_20_4_19 : ¬ Excess G 20 4 19 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
