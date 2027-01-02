import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_6_4_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 6 4 5 :=
  pair (by decide) (by decide) 1000000000000
    [(-3865112841606, -3725601047792), (-1933705488975, -1601965554596), (907414319994, 1205795801265), (3453510735502, 3559664076207)]
    ⟨10000000, [-1, 0, -1, 0],
        [[-4748262, -17690, 356, -28, 0, 35], [379766, -41193, -220, -18], [223727, 3763, 19, 1], [436998, -543, 251, 1]], -449⟩
    ⟨10000000, [1, 0, 1, 0],
        [[4751782, 17925, -167, 0, 268, 0], [-379642, 41375, 179, 0], [-223427, -3752, 12, -13], [-436999, 564, -257, -2]], 450⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
