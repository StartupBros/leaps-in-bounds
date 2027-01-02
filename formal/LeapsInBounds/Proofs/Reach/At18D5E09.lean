import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_18_5_9 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 5 9 :=
  pair (by decide) (by decide) 1000000000000
    [(-7242804703544, -7237057614737), (-4403634534390, -4387260540151), (-340006710447, -319513991147), (3888272133874, 3902809527331), (7067262426809, 7071934006402)]
    ⟨10000000000000, [2, 1, 1, 2, 0],
        [[12433970461270, -927296990, -58105, -385, 52759, 0], [-164824784176, 263854423, 81606, 6], [-38179791162, 100716933, 11259, 6], [-80403996653, -3306702, -12866, -7], [-7478798695, 433120, -1433, -1]], 1986224⟩
    ⟨100000000000, [-2, -1, -1, -2, 0],
        [[-124339680056, 9272989, 606, 0, 0, 159], [1648247937, -2638536, -808, -1], [381797941, -1007167, -110, 0], [804039971, 33067, 129, 0], [74787988, -4331, 14, 0]], -1986223⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
