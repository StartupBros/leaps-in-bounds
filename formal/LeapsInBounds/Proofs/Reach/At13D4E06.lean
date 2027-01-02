import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_13_4_6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 13 4 6 :=
  pair (by decide) (by decide) 1000000000000
    [(-5790518855551, -5747158701061), (-2574901133851, -2468206206702), (1754088585798, 1853577165284), (5468482669628, 5504636476455)]
    ⟨10000000000, [0, 1, 0, 0],
        [[3317730392, -4249205, 12406, -195, 8014, 867], [-636765378, -3740357, -10156, -54], [-135274344, 674641, -1674, 5], [88901560, 76055, 1790, 5]], 8115⟩
    ⟨1000000000, [0, -1, 0, 0],
        [[-331767089, 424985, -1133, 0, 119, 0], [63676571, 374102, 1010, 0], [13527549, -67460, 179, -3], [-8890158, -7602, -180, -1]], -8114⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
