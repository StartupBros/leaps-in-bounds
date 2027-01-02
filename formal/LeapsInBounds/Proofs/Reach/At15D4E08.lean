import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_15_4_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 15 4 8 :=
  pair (by decide) (by decide) 1000000000000
    [(-6238586789329, -6192948717971), (-2748382585648, -2635549855221), (1920524511175, 2026262413984), (5915068889635, 5953612133375)]
    ⟨1000000000, [1, 0, 1, 0],
        [[494663192, 156043, -174, 0, 130, 0], [-8269437, 329578, 337, 0], [-4772610, -11428, 5, -1], [-9459777, 609, -92, 0]], 21951⟩
    ⟨1000000000, [-1, 0, -1, 0],
        [[-494647908, -155982, 236, -3, 0, 48], [8269499, -329571, -334, -4], [4772668, 11433, 0, 0], [9459778, -609, 92, 0]], -21950⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
