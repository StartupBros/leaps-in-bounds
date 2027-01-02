import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_18_4_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 4 5 :=
  pair (by decide) (by decide) 1000000000000
    [(-6841315864934, -6820136012342), (-2952803578626, -2900153581925), (2182257811017, 2231886162184), (6541053428784, 6559211635841)]
    ⟨1000000000, [0, 0, 0, 1],
        [[166660288, 110322, -203, 0, 3, 0], [60746937, -44072, 75, 0], [13709581, -17141, 32, 0], [1815803, -2707, 5, 0]], 15644⟩
    ⟨1000000000, [0, 0, 0, -1],
        [[-166654062, -110322, 205, 0, 188, 7], [-60746937, 44072, -75, 0], [-13709581, 17141, -32, 0], [-1815804, 2707, -5, 0]], -15643⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
