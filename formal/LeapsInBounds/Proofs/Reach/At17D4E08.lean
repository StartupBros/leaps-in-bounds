import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_17_4_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 17 4 8 :=
  pair (by decide) (by decide) 1000000000000
    [(-6650754729678, -6613566335744), (-2896892352791, -2804599117804), (2088146487984, 2174988796351), (6335469892184, 6367207359498)]
    ⟨1000000000, [1, 0, 1, 0],
        [[495631210, 112969, -101, 0, 57, 0], [-6777273, 236976, 191, 0], [-3906321, -7219, 2, 0], [-7751332, 337, -44, 0]], 36843⟩
    ⟨100000000000, [-1, 0, -1, 0],
        [[-49562100024, -11294264, 12781, -121, 0, 2793], [677729836, -23697296, -18982, -171], [390634442, 722102, 20, 12], [775133206, -33670, 4401, 2]], -36842⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
