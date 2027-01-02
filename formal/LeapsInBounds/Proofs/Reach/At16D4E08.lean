import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_16_4_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 16 4 8 :=
  pair (by decide) (by decide) 1000000000000
    [(-6447939468873, -6406883897116), (-2823525243787, -2721818814713), (2006020832583, 2101535454981), (6128873685922, 6163737451003)]
    ⟨1000000000, [-1, 0, -1, 0],
        [[-495165773, -132040, 172, -2, 0, 36], [7461688, -277945, -250, -3], [4303431, 9018, 0, 0], [8534801, -448, 63, 0]], -28676⟩
    ⟨100000000000, [1, 0, 1, 0],
        [[49517823959, 13207916, -13135, 0, 8474, 0], [-746164872, 27794941, 25166, 0], [-430339535, -901460, 337, -35], [-853480043, 44832, -6272, -13]], 28677⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
