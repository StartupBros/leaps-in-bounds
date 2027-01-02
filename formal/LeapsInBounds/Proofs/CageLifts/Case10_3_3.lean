import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4617096300290,-4443257366364),(-658439943006,-329292925693),(3946389225981,4101697309372)]

private def c0 : Price :=
  ⟨⟨100000000,[-3,-2,0],
    [[-159905528,291302,2656,-240],[36237204,-189336,10541,76],[2279638,-151885,387,105],[]],-1466⟩,
    1263,105,825,438,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000,[3,2,0],
    [[160006,-291,-2,0],[-36237,189,-11,0],[-2280,152,0,0],[]],1467⟩,
    0,0,0,0,0,[]⟩

theorem exclude_10_3_3 : ¬ Excess G 10 3 3 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
