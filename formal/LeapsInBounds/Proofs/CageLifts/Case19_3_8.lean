import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6389389201868,-6159400118897),(-718184518722,-276243604623),(5665632806489,5877584637621)]

private def c0 : Price :=
  ⟨⟨10000000,[1,0,0],
    [[2315488,-6796,-60,2],[-757750,-3512,-34,0],[143608,1057,11,0],[]],1508⟩,
    11,0,11,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0],
    [[-23147094,68039,669,-8],[7577299,35099,320,-3],[-1436045,-10561,-104,1],[]],-1507⟩,
    18,1,0,18,0,[]⟩

theorem exclude_19_3_8 : ¬ Excess G 19 3 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
