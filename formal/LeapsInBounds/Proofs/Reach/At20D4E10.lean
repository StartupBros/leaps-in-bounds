import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_20_4_10 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 4 10 :=
  pair (by decide) (by decide) 1000000000000
    [(-7228754915444, -7193024888071), (-3115946208213, -3026867942762), (2309418064844, 2393644913405), (6915326182878, 6946204793363)]
    ⟨1000000000, [1, 0, 1, 0],
        [[496618339, 74408, -45, 0, 24, 0], [-5244496, 154908, 92, 0], [-3018671, -3991, 1, 0], [-5997444, 157, -17, 0]], 71950⟩
    ⟨100000000000, [-1, 0, -1, 0],
        [[-49661365039, -7440008, 5841, -40, 0, 1375], [524450865, -15490755, -9104, -57], [301868182, 399176, 6, 3], [599744371, -15689, 1715, 1]], -71949⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
