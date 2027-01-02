import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_15_4_10 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 15 4 10 :=
  pair (by decide) (by decide) 1000000000000
    [(-6244151874372, -6187097451726), (-2762412626606, -2621353213228), (1907167497475, 2039355033942), (5910155044389, 5958337590125)]
    ⟨10000000000, [1, 0, 1, 0],
        [[4946599567, 1561034, -1592, 0, 984, 0], [-82687125, 3296163, 3387, 0], [-47725748, -114251, 68, -6], [-94599587, 6092, -916, -2]], 21950⟩
    ⟨10000000000, [-1, 0, -1, 0],
        [[-4946507883, -1560005, 2540, -46, 0, 543], [82687563, -3295828, -3412, -32], [47726882, 114337, 23, 1], [94599572, -6082, 912, 1]], -21949⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
