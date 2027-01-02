import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4532930635693,-4532930635688),(-493151952152,-493151952147),(4026082587838,4026082587843)]

private def c0 : Price :=
  ⟨⟨100000,[1,0,0],
    [[23250,0,0,0],[-10218,0,0,0],[2892,0,0,0],[]],210⟩,
    0,0,0,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000,[-1,0,0],
    [[-23141,0,0,0],[10218,0,0,0],[-2892,0,0,0],[]],-209⟩,
    0,0,0,0,0,[]⟩

theorem exclude_10_3_0 : ¬ Excess G 10 3 0 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
