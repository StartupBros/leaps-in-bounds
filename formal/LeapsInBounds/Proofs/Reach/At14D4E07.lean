import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_14_4_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 14 4 7 :=
  pair (by decide) (by decide) 1000000000000
    [(-6018926397412, -5974186129273), (-2663567364433, -2553200721228), (1838611820600, 1941795265858), (5695958227847, 5733515298039)]
    ⟨100000000, [-1, 0, -1, 0],
        [[-49401541, -18647, 33, 0, 0, 6], [923474, -39568, -46, -1], [533384, 1475, 0, 0], [1056470, -84, 14, 0]], -16483⟩
    ⟨100000000, [1, 0, 1, 0],
        [[49403744, 18653, -25, 0, 18, 0], [-923467, 39568, 46, 0], [-533377, -1474, 1, 0], [-1056470, 84, -14, 0]], 16484⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
