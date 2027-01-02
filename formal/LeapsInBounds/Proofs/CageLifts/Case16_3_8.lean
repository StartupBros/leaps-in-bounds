import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5890892793186,-5614010885624),(-762060665123,-231955883791),(5122848676974,5376071550749)]

private def c0 : Price :=
  ⟨⟨100000000,[1,0,0],
    [[23113656,-89209,-1012,40],[-8216607,-50000,-644,0],[1727695,16791,227,-2],[]],891⟩,
    227,0,227,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0],
    [[-23103872,89397,1174,-19],[8216100,49932,598,-7],[-1727595,-16777,-218,3],[]],-890⟩,
    40,3,0,40,0,[]⟩

theorem exclude_16_3_8 : ¬ Excess G 16 3 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
