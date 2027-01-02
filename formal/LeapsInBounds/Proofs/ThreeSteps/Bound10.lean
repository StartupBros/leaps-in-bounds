import LeapsInBounds.Proofs.ThreeSteps.Improved
import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 10 excludes defects below 5. -/

theorem missing_10_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 3 0 :=
  no_defE_of_cert 10000000000
    [(-45329306359, -45329306354), (-4931519524, -4931519519), (40260825876, 40260825881)]
    ⟨100000, [0, 1, 0],
      [[45251, 0, 0, 0], [-2776, 0, 0, 0], [-5477, 0, 0, 0]], 417⟩
    ⟨100000, [0, -1, 0],
      [[-45143, 0, 0, 0], [2776, 0, 0, 0], [5477, 0, 0, 0]], -416⟩
    (by decide +kernel)

theorem missing_10_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 3 1 :=
  no_defE_of_cert 10000000000
    [(-45615528131, -45036986353), (-5480144323, -4384471869), (39999999997, 40517130679)]
    ⟨100000, [0, 1, 0],
      [[45303, 134, -23, 0], [-2776, 292, 0, 0], [-5480, -16, 0, 0]], 417⟩
    ⟨1000000, [0, -1, 0],
      [[-451933, -1342, -337, 0], [27763, -2922, 0, 0], [54802, 158, 0, 0]], -416⟩
    (by decide +kernel)

theorem missing_10_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 3 2 :=
  no_defE_of_cert 10000000000
    [(-45895980198, -44738207714), (-6030909314, -3838454134), (39734434330, 40769117030)]
    ⟨100000, [0, 1, 0],
      [[45244, 138, 0, -3], [-2771, 294, -3, -1], [-5482, -16, -3, 0]], 416⟩
    ⟨100000, [0, -1, 0],
      [[-45166, -134, -6, 0], [2776, -293, 0, 0], [5483, 16, 3, 0]], -415⟩
    (by decide +kernel)

theorem missing_10_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 3 3 :=
  exclude_more 972 (by norm_num; exact ten) 10000000000
    [(-46170963005, -44432573661), (-6584399433, -3292929254), (39463892257, 41016973096)]
    [ ⟨100000, [0, 1, 0],
      [[45294, 142, 0, -2], [-2761, 296, -3, -1], [-5483, -15, -3, 0]], 416⟩,
      ⟨100000, [0, -1, 0],
      [[-45106, -135, -6, 0], [2777, -293, 0, 0], [5486, 16, 3, 0]], -414⟩,
      ⟨100000, [1, 0, 0],
      [[23270, -187, -5, 0], [-10228, -132, -3, 0], [2897, 61, 2, 0]], 210⟩,
      ⟨1000000, [-1, 0, 0],
      [[-231354, 1881, 23, -1], [102348, 1326, 23, 0], [-28959, -611, -20, -1]], -208⟩,
      ⟨100000, [0, 0, 1],
      [[31670, 52, -1, 0], [13005, -161, 4, 0], [2588, -45, 1, 0]], 284⟩,
      ⟨100000, [0, 0, -1],
      [[-31523, -51, 1, 0], [-13003, 161, -4, 0], [-2588, 45, -1, 0]], -282⟩,
      ⟨10000000, [2, 1, 0],
      [[9153665, -23907, -387, -19], [-2323263, 2854, -700, -1], [30886, 10655, 67, 8]], 833⟩ ]
    (by decide +kernel)

theorem missing_10_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 10 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-46440752148, -44119645728), (-7141228233, -2747365001), (39188117147, 41260873963)]
    ⟨10000000, [0, 1, 0],
      [[4523379, 13522, 748, 0, 0, 249], [-277607, 29320, -3, 0], [-548811, -1591, -270, -3]], 415⟩
    ⟨100000, [0, -1, 0],
      [[-45164, -135, -2, -2, 2, 0], [2774, -293, 0, 0], [5489, 16, 3, 0]], -414⟩
    (by decide +kernel)

theorem upper_10 : DegreeDiameter.UpperBound 10 3 906 := by
  have hsum : 5 ≤ ∑ j ∈ range 3, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 3 5 906 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_10_0 (h.toDefE (by omega))
  · exact missing_10_1 (h.toDefE (by omega))
  · exact missing_10_2 (h.toDefE (by omega))
  · exact missing_10_3 (h.toDefE (by omega))
  · exact missing_10_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
