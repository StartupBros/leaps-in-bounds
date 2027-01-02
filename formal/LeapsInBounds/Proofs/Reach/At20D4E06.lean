import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_20_4_6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 4 6 :=
  pair (by decide) (by decide) 1000000000000
    [(-7221693412931, -7200256700683), (-3098183072564, -3044739772756), (2326345121189, 2376878144637), (6921561628610, 6940088064498)]
    ⟨10000000000, [0, 0, 0, 1],
        [[1644664011, 907544, -1345, 0, 19, 0], [570722465, -331402, 454, -1], [122440496, -123257, 183, 0], [15438525, -18547, 28, 0]], 23797⟩
    ⟨1000000000, [0, 0, 0, -1],
        [[-164463599, -90755, 136, 0, 121, 6], [-57072244, 33140, -45, 0], [-12244050, 12326, -18, 0], [-1543852, 1855, -3, 0]], -23796⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
