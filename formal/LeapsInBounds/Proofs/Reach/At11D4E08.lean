import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_11_4_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 11 4 8 :=
  pair (by decide) (by decide) 1000000000000
    [(-5320984572828, -5244446402220), (-2429674135043, -2242471687248), (1532590504138, 1706029450596), (4968091086666, 5030865755939)]
    ⟨1000000000, [-1, 0, -1, 0],
        [[-491134655, -349520, 1236, -39, 0, 220], [13638886, -755037, -1404, -26], [7906271, 36206, 21, 1], [15615811, -2683, 575, 1]], -6016⟩
    ⟨1000000000, [1, 0, 1, 0],
        [[491164101, 350191, -682, 0, 627, 0], [-13638620, 755283, 1368, 0], [-7905536, -36138, 48, -7], [-15615825, 2693, -580, -2]], 6017⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
