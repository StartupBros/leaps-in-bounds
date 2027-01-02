import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_20_4_9 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 4 9 :=
  pair (by decide) (by decide) 1000000000000
    [(-7226993406330, -7194836962531), (-3111507616595, -3031338807521), (2313653890600, 2389456680028), (6916887899098, 6944678323251)]
    ⟨1000000000, [-1, 0, -1, 0],
        [[-496609874, -74399, 58, 0, 0, 14], [5244600, -154906, -91, -1], [3018682, 3992, 0, 0], [5997427, -157, 17, 0]], -71949⟩
    ⟨100000000000, [1, 0, 1, 0],
        [[49661519435, 7440503, -4649, 0, 2215, 0], [-524458996, 15490620, 9177, 0], [-301867279, -399129, 82, -6], [-599742644, 15688, -1714, -2]], 71950⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
