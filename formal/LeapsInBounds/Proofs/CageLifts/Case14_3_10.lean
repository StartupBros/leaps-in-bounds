import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5570647190736,-5169098568652),(-881064357905,-114934932925),(4685582123658,5050162926559)]

private def c0 : Price :=
  ⟨⟨10000000,[0,0,1],
    [[3023718,4218,-17,-3],[1067426,-7729,109,0],[181693,-1876,26,0],[]],773⟩,
    26,0,26,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-30221924,-43054,694,0],[-10672869,77122,-994,-18],[-1816835,18751,-258,-4],[]],-772⟩,
    0,0,0,0,0,[]⟩

theorem exclude_14_3_10 : ¬ Excess G 14 3 10 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
