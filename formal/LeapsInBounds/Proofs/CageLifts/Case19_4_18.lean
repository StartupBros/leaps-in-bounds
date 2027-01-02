import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7057939706947,-6988057047727),(-3086664828104,-2912676838565),(2197752795405,2362013796105),(6712708079726,6772863750108)]

private def c0 : Price :=
  ⟨⟨1000000000000,[0,0,0,1],
    [[165503435404,99822909,-156423,221],[58827430109,-38065446,56506,27],[12935967684,-14470274,23667,27],[1670650165,-2229441,3935,15],[]],19405⟩,
    13877,27,7898,2043,13877,[]⟩

private def c1 : Price :=
  ⟨⟨100000000000,[0,0,0,-1],
    [[-16549929656,-9983776,17037,0],[-5882742298,3806543,-5628,-21],[-1293596534,1447032,-2358,-7],[-167064705,222927,-377,-1],[]],-19404⟩,
    0,0,0,0,0,[]⟩

theorem exclude_19_4_18 : ¬ Excess G 19 4 18 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
