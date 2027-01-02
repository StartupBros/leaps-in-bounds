import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_20_4_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 4 8 :=
  pair (by decide) (by decide) 1000000000000
    [(-7225229325992, -7196646282301), (-3107067582191, -3035807714666), (2317886991938, 2385266156330), (6918447708162, 6943150048720)]
    ⟨10000000000, [-1, 0, -1, 0],
        [[-4966130841, -743984, 583, -4, 0, 137], [52446909, -1549053, -910, -6], [30186817, 39916, 1, 0], [59974094, -1569, 171, 0]], -71950⟩
    ⟨1000000000, [1, 0, 1, 0],
        [[496618811, 74402, -48, 0, 20, 0], [-5244683, 154904, 92, 0], [-3018675, -3991, 1, 0], [-5997409, 157, -17, 0]], 71951⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
