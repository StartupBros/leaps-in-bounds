import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_10_4_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 4 7 :=
  pair (by decide) (by decide) 1000000000000
    [(-5061218897959, -4982467658586), (-2332493689920, -2140599050931), (1431983266910, 1609074913310), (4705886435195, 4769834681980)]
    ⟨1000000000, [-1, 0, -1, 0],
        [[-489637149, -448857, 2021, -75, 0, 333], [15948071, -978050, -2161, -50], [9260100, 51841, 41, 2], [18264803, -4260, 1022, 2]], -4027⟩
    ⟨100000000, [1, 0, 1, 0],
        [[48969450, 44952, -113, 0, 111, 0], [-1594774, 97845, 212, 0], [-925899, -5179, 8, -2], [-1826483, 428, -103, 0]], 4028⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
