import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_10_4_6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 4 6 :=
  pair (by decide) (by decide) 1000000000000
    [(-5055837876738, -4988354821306), (-2318887561923, -2154452303328), (1444876049102, 1596633167978), (4710609215250, 4765414130964)]
    ⟨1000000000, [2, 1, 3, 0],
        [[1659971349, -16521, 4663, 0, 1070, 1554], [-50924152, 1995189, 4279, 0], [-67332469, 133210, -1633, -7], [-35472335, -7069, -1869, -12]], 13637⟩
    ⟨100000000, [-2, -1, -3, 0],
        [[-165991153, 1676, -350, -3, 0, 0], [5092467, -199512, -421, -13], [6733365, -13322, 179, 0], [3547232, 707, 187, 0]], -13636⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
