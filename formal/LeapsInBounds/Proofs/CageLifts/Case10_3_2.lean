import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4589598019578,-4473820771612),(-603090931162,-383845413658),(3973443433233,4076911702777)]

private def c0 : Price :=
  ⟨⟨100000,[1,0,0],
    [[23187,-187,-5,0],[-10225,-132,-3,0],[2896,61,2,0],[]],210⟩,
    2,0,2,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000,[-1,0,0],
    [[-23088,187,5,0],[10225,132,3,0],[-2896,-61,-2,0],[]],-209⟩,
    3,0,0,0,0,[]⟩

theorem exclude_10_3_2 : ¬ Excess G 10 3 2 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
