import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_18_4_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 4 8 :=
  pair (by decide) (by decide) 1000000000000
    [(-6847593554265, -6813703808782), (-2968553537349, -2884308052136), (2167294765516, 2246704711345), (6535552634786, 6564606840884)]
    ⟨1000000000, [1, 0, 1, 0],
        [[496007940, 97518, -78, 0, 40, 0], [-6191444, 203987, 147, 0], [-3566762, -5858, 1, 0], [-7080810, 257, -32, 0]], 46639⟩
    ⟨10000000000, [-1, 0, -1, 0],
        [[-4959995544, -974997, 968, -8, 0, 218], [61914613, -2039853, -1466, -12], [35667777, 58593, 1, 1], [70808099, -2572, 316, 0]], -46638⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
