import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6255959249358,-5950955264649),(-790265194494,-204900540008),(5460859789363,5741220459146)]

private def c0 : Price :=
  ⟨⟨100000000,[0,0,1],
    [[29423464,33789,-226,-14],[9244447,-44957,422,0],[1399722,-9773,95,0],[]],1623⟩,
    95,0,95,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-29413971,-33863,353,0],[-9244057,44944,-389,-5],[-1399669,9772,-90,-1],[]],-1622⟩,
    0,0,0,0,0,[]⟩

theorem exclude_18_3_10 : ¬ Excess G 18 3 10 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
