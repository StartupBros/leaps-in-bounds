import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5516203279606,-5236067977497),(-763932022503,-229211704623),(4745414984227,5000000000002)]

private def c0 : Price :=
  ⟨⟨100000000,[0,0,1],
    [[30238869,42825,-424,-44],[10670516,-77054,1060,2],[1816151,-18727,267,2],[]],772⟩,
    267,2,267,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨100000000,[0,0,-1],
    [[-30211662,-42969,660,0],[-10669876,77023,-990,-17],[-1816051,18725,-256,-4],[]],-771⟩,
    0,0,0,0,0,[]⟩

theorem exclude_14_3_7 : ¬ Excess G 14 3 7 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
