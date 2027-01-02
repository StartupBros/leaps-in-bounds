import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_19_4_6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 19 4 6 :=
  pair (by decide) (by decide) 1000000000000
    [(-7035106764428, -7011820506432), (-3028950359887, -2970976572683), (2252952505854, 2307687535317), (6733083331002, 6753130831257)]
    ⟨100000000000, [-1, 0, -1, 0],
        [[-49632919076, -8485634, 7441, -58, 0, 1712], [568562770, -17708382, -11477, -81], [327370645, 481057, 10, 5], [650163558, -19958, 2306, 1]], -58270⟩
    ⟨1000000000, [1, 0, 1, 0],
        [[496336973, 84860, -65, 0, 24, 0], [-5685622, 177083, 115, 0], [-3273701, -4810, 1, 0], [-6501636, 200, -23, 0]], 58271⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
