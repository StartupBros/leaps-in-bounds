import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5564224385035,-5498126360420),(-2511960566795,-2349771174021),(1638163657428,1788943048112),(5221143879104,5275831901628)]

private def c0 : Price :=
  ⟨⟨1000000000,[0,1,0,0],
    [[330256169,-507472,1935,38],[-66069056,-462051,-1520,0],[-14500666,88281,-232,0],[10132912,10056,286,-2],[]],5793⟩,
    286,0,0,0,286,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000,[0,-1,0,0],
    [[-330219595,507341,-1651,-21],[66068343,462130,1434,-15],[14500968,-88307,267,3],[-10132961,-10051,-292,1],[]],-5792⟩,
    55,3,345,0,53,[]⟩

theorem exclude_12_4_8 : ¬ Excess G 12 4 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
