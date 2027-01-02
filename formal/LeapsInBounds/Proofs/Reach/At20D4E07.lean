import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_20_4_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 4 7 :=
  pair (by decide) (by decide) 1000000000000
    [(-7223462664767, -7198452858125), (-3102626076898, -3040274693377), (2322117393843, 2381073318999), (6920005616024, 6941619964301)]
    ⟨10000000000, [1, 0, 1, 0],
        [[4966155110, 744015, -502, 0, 190, 0], [-52447761, 1549049, 915, 0], [-30186764, -39913, 5, -1], [-59973922, 1569, -171, 0]], 71951⟩
    ⟨1000000000, [-1, 0, -1, 0],
        [[-496609399, -74398, 58, 0, 0, 14], [5244782, -154904, -91, -1], [3018682, 3992, 0, 0], [5997392, -157, 17, 0]], -71950⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
