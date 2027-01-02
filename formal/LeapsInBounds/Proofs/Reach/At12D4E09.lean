import LeapsInBounds.Proofs.Reach.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem absent_12_4_9 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 12 4 9 :=
  pair (by decide) (by decide) 1000000000000
    [(-5568200409367, -5493828782267), (-2522026608578, -2339533779511), (1628582173724, 1798232742499), (5217622648346, 5279152015155)]
    ⟨10000000000, [-1, 0, -1, 0],
        [[-4923251959, -2784342, 7940, -208, 0, 1509], [118377394, -5972471, -9455, -145], [68529400, 261444, 115, 5], [135505820, -17643, 3413, 5]], -8665⟩
    ⟨1000000000, [1, 0, 1, 0],
        [[492343585, 278702, -350, 0, 365, 0], [-11837951, 597418, 902, 0], [-6852602, -26136, 16, 0], [-13550655, 1770, -349, -1]], 8666⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.Reach
