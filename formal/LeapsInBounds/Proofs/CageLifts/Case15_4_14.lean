import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6255193603617,-6175291868315),(-2790436658855,-2592884316172),(1880348622942,2065467837475),(5900260689695,5967729296847)]

private def c0 : Price :=
  ⟨⟨10000000000,[0,0,0,1],
    [[1709900247,1539332,-3850,10],[678127062,-725719,1750,2],[167038845,-304672,809,2],[24088550,-52315,152,1],[]],7570⟩,
    483,2,253,78,483,[]⟩

private def c1 : Price :=
  ⟨⟨10000000000,[0,0,0,-1],
    [[-1709767265,-1539800,4313,0],[-678126927,725765,-1746,-10],[-167038787,304685,-807,-4],[-24088434,52306,-144,-1],[]],-7569⟩,
    0,0,0,0,0,[]⟩

theorem exclude_15_4_14 : ¬ Excess G 15 4 14 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
