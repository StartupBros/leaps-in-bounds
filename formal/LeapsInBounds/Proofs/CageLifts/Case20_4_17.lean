import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7241014284502,-7180262318172),(-3146978302687,-2995514607992),(2279688878296,2422900358617),(6904340262242,6956840014199)]

private def c0 : Price :=
  ⟨⟨100000000000,[1,0,0,0],
    [[13246954865,13641992,-24531,-82],[-4785276664,2844046,-4818,2],[1109537044,-1333461,2490,2],[-178641935,266077,-516,-1],[]],19194⟩,
    623,2,0,0,623,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000000,[-1,0,0,0],
    [[-132466406119,-136427935,254144,737],[47852712076,-28437524,45144,7],[-11095358048,13333947,-24216,-31],[1786417386,-2660667,5048,7],[]],-19193⟩,
    7164,7,0,2110,7158,[]⟩

theorem exclude_20_4_17 : ¬ Excess G 20 4 17 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
