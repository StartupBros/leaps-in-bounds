import LeapsInBounds.Proofs.ThreeSteps.Bound18
import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


theorem missing_18_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 3 5 :=
  Pairs.pair (by decide) 100000000000000
    [(-618414948021302, -603197716353699), (-64271798986700, -35059346152509), (553474294173786, 567469515340425)]
    ⟨10000000, [0, 1, 0],
      [[4744881, 4022, 111, 1, 0, 33], [-147038, 8408, 0, 1], [-292051, -244, -22, 0]], 2629⟩
    ⟨10000000, [0, -1, 0],
      [[-4743831, -4029, -60, -17, 17, 0], [147021, -8405, -3, 0], [292052, 245, 22, 0]], -2628⟩
    (by decide +kernel)

theorem strong_18 : DegreeDiameter.UpperBound 18 3 5521 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 3 6 5521 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_18_0 (h.toDefE (by omega))
  · exact missing_18_1 (h.toDefE (by omega))
  · exact missing_18_2 (h.toDefE (by omega))
  · exact missing_18_3 (h.toDefE (by omega))
  · exact missing_18_4 (h.toDefE (by omega))
  · exact missing_18_5 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
