import LeapsInBounds.Proofs.ThreeSteps.Bound20
import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


theorem missing_20_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 3 5 :=
  Pairs.pair (by decide) 100000000000000
    [(-650823425856042, -637228132326876), (-62771867673124, -36618449973855), (587441875829872, 600000000000026)]
    ⟨10000000, [0, 1, 0],
      [[4771731, 3244, 81, 0, 0, 24], [-131564, 6750, 0, 0], [-261487, -175, -14, 0]], 3644⟩
    ⟨100000000, [0, -1, 0],
      [[-47709000, -32486, -484, -107, 107, 0], [1315540, -67486, -15, 0], [2614875, 1761, 141, 0]], -3643⟩
    (by decide +kernel)

theorem strong_20 : DegreeDiameter.UpperBound 20 3 7615 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 3 6 7615 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_20_0 (h.toDefE (by omega))
  · exact missing_20_1 (h.toDefE (by omega))
  · exact missing_20_2 (h.toDefE (by omega))
  · exact missing_20_3 (h.toDefE (by omega))
  · exact missing_20_4 (h.toDefE (by omega))
  · exact missing_20_5 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
