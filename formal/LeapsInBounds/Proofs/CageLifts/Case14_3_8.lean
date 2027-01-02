import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5534538944149,-5214067707294),(-802804167867,-191170781188),(4725709725334,5016871875164)]

private def c0 : Price :=
  ⟨⟨100000000,[1,0,0],
    [[23096563,-110187,-1497,76],[-8749247,-65927,-1073,0],[1997927,24174,410,-4],[]],592⟩,
    410,0,410,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0],
    [[-23087093,110581,1838,-38],[8748175,65764,973,-14],[-1997700,-24139,-390,6],[]],-591⟩,
    75,6,0,75,0,[]⟩

theorem exclude_14_3_8 : ¬ Excess G 14 3 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
