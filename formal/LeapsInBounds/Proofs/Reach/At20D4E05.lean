import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_20_4_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 4 5 :=
  pair (by decide) (by decide) 1000000000000
    [(-7219921560702, -7202057820586), (-3093738540983, -3049202981829), (2330570198743, 2372680609753), (6923115751815, 6938554343788)]
    ⟨1000000000, [0, 1, 0, 0],
        [[338923110, -165150, 194, -1, 97, 28], [-51827236, -121762, -136, 0], [-9225350, 16317, -18, 0], [4453508, 1698, 14, 0]], 49047⟩
    ⟨10000000000, [0, -1, 0, 0],
        [[-3389187948, 1651525, -1903, 0, 79, 0], [518272409, 1217633, 1368, 0], [92253522, -163169, 185, -1], [-44535082, -16977, -143, 0]], -49046⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
