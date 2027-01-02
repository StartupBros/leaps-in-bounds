import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6091513490297,-5767030872947),(-808589138774,-186614805961),(5278128296255,5575620011724)]

private def c0 : Price :=
  ⟨⟨1000000000,[2,1,0],
    [[935379979,-1170807,-5457,145],[-175343221,66390,-9724,0],[1337251,255734,539,-35],[]],4354⟩,
    539,0,539,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000,[-2,-1,0],
    [[-935296606,1171486,6021,-191],[175342888,-66608,9684,2],[-1336989,-255708,-517,32],[]],-4353⟩,
    635,32,59,576,0,[]⟩

theorem exclude_17_3_10 : ¬ Excess G 17 3 10 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
