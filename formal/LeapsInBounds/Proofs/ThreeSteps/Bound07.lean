import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 7 excludes defects below 6. -/

theorem missing_7_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 7 3 0 :=
  no_defE_of_cert 10000000000
    [(-37643693939, -37643693934), (-4898000785, -4898000780), (32541694716, 32541694721)]
    ⟨100000, [0, 1, 0],
      [[42951, 0, 0, 0], [-4162, 0, 0, 0], [-8157, 0, 0, 0]], 133⟩
    ⟨100000, [0, -1, 0],
      [[-42619, 0, 0, 0], [4162, 0, 0, 0], [8157, 0, 0, 0]], -132⟩
    (by decide +kernel)

theorem missing_7_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 7 3 2 :=
  no_defE_of_cert 10000000000
    [(-38482170778, -36736977824), (-6543335071, -3273273095), (31755443871, 33280312897)]
    ⟨100000, [0, 1, 0],
      [[42913, 293, 0, -9], [-4146, 648, -9, -3], [-8180, -51, -16, -1]], 132⟩
    ⟨100000, [0, -1, 0],
      [[-42686, -283, -18, -1], [4163, -643, 1, -1], [8184, 52, 14, 0]], -131⟩
    (by decide +kernel)

theorem missing_7_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 7 3 4 :=
  Pairs.rule (by decide) 10000000000
    [(-39264610710, -35744731062), (-8233541372, -1647768754), (30912379461, 33978272437)]
    [ ⟨100000, [0, 1, 0],
      [[43187, 289, 25, 0, 0, 8], [-4159, 648, 0, 0], [-8209, -53, -13, 0]], 132⟩,
      ⟨100000, [0, -1, 0],
      [[-42715, -304, 3, -10, 10, 0], [4143, -637, -6, 0], [8219, 51, 16, 0]], -130⟩,
      ⟨100000, [1, 0, 0],
      [[23771, -347, 10, -12, 12, 0], [-12100, -269, -20, 0], [4397, 169, 12, 0]], 71⟩,
      ⟨1000000, [-1, 0, 0],
      [[-233511, 3314, 233, -32, 32, 67], [120946, 2930, 129, 0], [-43812, -1735, -84, -10]], -68⟩,
      ⟨100000, [0, 0, 1],
      [[33781, 38, 4, -3, 3, 0], [16240, -364, 13, 0], [3823, -119, 4, 0]], 98⟩,
      ⟨100000, [0, 0, -1],
      [[-33579, -38, 4, -1, 1, 1], [-16241, 364, -14, 0], [-3824, 120, -5, 0]], -96⟩,
      ⟨10000000, [1, 3, 0],
      [[15222921, 53887, 5478, 0, 0, 1826], [-2456803, 165843, -1492, 0], [-2024154, 1492, -3136, -33]], 462⟩ ]
    (by decide +kernel)

theorem upper_7 : DegreeDiameter.UpperBound 7 3 296 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 3 6 296 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
