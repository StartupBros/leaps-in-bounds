import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5576101560970,-5485170218964),(-2542144567883,-2319012051126),(1609354066051,1816773174007),(5210541612841,5285759546045)]

private def c0 : Price :=
  ⟨⟨10000000000,[1,0,0,0],
    [[1342016679,4052900,-19911,154],[-622212599,1127764,-5303,1],[187146536,-684833,3675,1],[-41300651,188814,-1184,-15],[]],2364⟩,
    1838,1,0,0,1838,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000,[-1,0,0,0],
    [[-134180786,-405687,2468,32],[62220735,-112643,480,-5],[-18714587,68450,-361,0],[4129917,-18870,105,0],[]],-2363⟩,
    140,0,0,34,139,[]⟩

theorem exclude_12_4_11 : ¬ Excess G 12 4 11 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
