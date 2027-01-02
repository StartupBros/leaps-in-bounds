import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_18_4_6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 4 6 :=
  pair (by decide) (by decide) 1000000000000
    [(-6843412271182, -6817996028994), (-2958055682777, -2894874525442), (2177274116330, 2236829107290), (6539222604481, 6561012680295)]
    ⟨100000000000, [0, 1, 0, 0],
        [[33734436672, -20781955, 30107, -126, 16938, 3510], [-5455525589, -15990854, -22142, -102], [-1014283564, 2300049, -3150, 14], [526493811, 244976, 2639, 2]], 31672⟩
    ⟨1000000000, [0, -1, 0, 0],
        [[-337340577, 207825, -292, 0, 16, 0], [54555270, 159912, 223, 0], [10142843, -23000, 32, 0], [-5264938, -2450, -26, 0]], -31671⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
