import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_6_4_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 6 4 4 :=
  pair (by decide) (by decide) 1000000000000
    [(-3852518840786, -3741145990027), (-1900760036768, -1635913610740), (938675666522, 1176992309721), (3464913717074, 3549756785004)]
    ⟨1000000, [0, -1, -1, 0],
        [[-647306, 2503, -63, 0, 39, 0], [33085, -181, -4, 0], [86698, -1344, 33, -1], [-3307, 158, -6, 0]], -605⟩
    ⟨10000000, [0, 1, 1, 0],
        [[6477175, -25092, 700, -32, 0, 213], [-330947, 1861, 9, 5], [-866906, 13428, -316, 5], [33061, -1578, 60, -1]], 606⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
