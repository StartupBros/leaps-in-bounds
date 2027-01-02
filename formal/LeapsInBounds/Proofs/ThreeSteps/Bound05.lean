import LeapsInBounds.Proofs.ThreeSteps.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 5 excludes defects below 4. -/

theorem missing_5_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 5 3 0 :=
  no_defE_of_cert 10000000000
    [(-31413361159, -31413361154), (-4848619531, -4848619526), (26261980683, 26261980688)]
    ⟨100000, [0, 1, 0],
      [[40255, 0, 0, 0], [-6233, 0, 0, 0], [-12100, 0, 0, 0]], 45⟩
    ⟨100000, [0, -1, 0],
      [[-39304, 0, 0, 0], [6233, 0, 0, 0], [12100, 0, 0, 0]], -44⟩
    (by decide +kernel)

theorem missing_5_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 5 3 2 :=
  no_defE_of_cert 10000000000
    [(-32635428477, -29999999998), (-7320508078, -2443599237), (25079027711, 27320508078)]
    ⟨1000000, [1, 2, 0],
      [[1030662, 6505, 424, 59], [-265682, 22266, -640, 136], [-178583, 1432, -930, -8]], 111⟩
    ⟨100000, [-1, -2, 0],
      [[-102473, -646, -40, -6], [26566, -2229, 62, -14], [17858, -143, 93, 1]], -110⟩
    (by decide +kernel)

theorem upper_5 : DegreeDiameter.UpperBound 5 3 102 := by
  have hsum : 4 ≤ ∑ j ∈ range 3, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 3 4 102 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_5_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_5_2 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
