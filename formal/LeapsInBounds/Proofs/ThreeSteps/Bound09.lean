import LeapsInBounds.Proofs.ThreeSteps.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 9 excludes defects below 4. -/

theorem missing_9_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 9 3 0 :=
  no_defE_of_cert 10000000000
    [(-42929513809, -42929513804), (-4923094844, -4923094839), (37852608646, 37852608651)]
    ⟨100000, [0, 1, 0],
      [[44640, 0, 0, 0], [-3123, 0, 0, 0], [-6151, 0, 0, 0]], 298⟩
    ⟨100000, [0, -1, 0],
      [[-44489, 0, 0, 0], [3123, 0, 0, 0], [6151, 0, 0, 0]], -297⟩
    (by decide +kernel)

theorem missing_9_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 9 3 2 :=
  no_defE_of_cert 10000000000
    [(-43565210048, -42260899812), (-6158936790, -3696174369), (37261384415, 38419836605)]
    ⟨100000, [1, 2, 0],
      [[112470, 115, 10, 0], [-16982, 571, -6, 0], [-9057, 38, -6, 0]], 745⟩
    ⟨100000, [-1, -2, 0],
      [[-112394, -115, -10, 0], [16982, -571, 5, 0], [9057, -38, 6, 0]], -744⟩
    (by decide +kernel)

theorem upper_9 : DegreeDiameter.UpperBound 9 3 654 := by
  have hsum : 4 ≤ ∑ j ∈ range 3, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 3 4 654 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_9_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_9_2 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
