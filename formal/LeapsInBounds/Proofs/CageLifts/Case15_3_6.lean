import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5680904708408,-5458420772659),(-709061620781,-283655803762),(4964560512168,5167482393443)]

private def c0 : Price :=
  ⟨⟨1000000,[1,0,0],
    [[231206,-988,-13,1],[-84681,-571,-8,0],[18524,200,3,0],[]],731⟩,
    3,0,3,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0],
    [[-23100342,98927,1425,-24],[8467716,56998,759,-11],[-1852303,-19975,-288,4],[]],-730⟩,
    57,4,0,54,0,[]⟩

theorem exclude_15_3_6 : ¬ Excess G 15 3 6 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
