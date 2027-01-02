import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4561552812811,-4503698635571),(-548014432037,-438447187189),(3999999999998,4051713067610)]

private def c0 : Price :=
  ⟨⟨100000,[1,0,0],
    [[23220,-186,-21,0],[-10221,-132,0,0],[2894,61,0,0],[]],210⟩,
    0,0,0,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000,[-1,0,0],
    [[-23112,186,-29,0],[10221,132,0,0],[-2894,-61,0,0],[]],-209⟩,
    0,0,0,0,0,[]⟩

theorem exclude_10_3_1 : ¬ Excess G 10 3 1 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
