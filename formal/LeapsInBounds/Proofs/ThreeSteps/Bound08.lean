import LeapsInBounds.Proofs.ThreeSteps.Window
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 8 excludes defects below 4. -/

theorem missing_8_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 8 3 0 :=
  no_defE_of_cert 10000000000
    [(-40378532393, -40378532388), (-4912307214, -4912307209), (35290839600, 35290839605)]
    ⟨100000, [0, 1, 0],
      [[44032, 0, 0, 0], [-3568, 0, 0, 0], [-7013, 0, 0, 0]], 205⟩
    ⟨100000, [0, -1, 0],
      [[-43814, 0, 0, 0], [3568, 0, 0, 0], [7013, 0, 0, 0]], -204⟩
    (by decide +kernel)

theorem missing_8_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 8 3 1 :=
  no_defE_of_cert 10000000000
    [(-40745554581, -39999999998), (-5615528131, -4212360172), (34957914751, 35615528131)]
    ⟨100000, [0, 1, 0],
      [[43913, 213, -49, 0], [-3569, 476, 0, 0], [-7021, -33, 0, 0]], 204⟩
    ⟨100000, [0, -1, 0],
      [[-43694, -213, -71, 0], [3569, -476, 0, 0], [7021, 33, 0, 0]], -203⟩
    (by decide +kernel)

theorem missing_8_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 8 3 2 :=
  no_defE_of_cert 10000000000
    [(-41101956886, -39608937505), (-6323563332, -3514216013), (34616172896, 35932500839)]
    ⟨100000, [-1, -2, 0],
      [[-111014, -165, -14, 0], [18473, -743, 9, -1], [10321, -50, 10, 0]], -511⟩
    ⟨100000, [1, 2, 0],
      [[111129, 165, 14, 0], [-18473, 743, -9, 1], [-10321, 50, -10, 0]], 512⟩
    (by decide +kernel)

theorem missing_8_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 8 3 3 :=
  exclude 10000000000
    [(-41448521910, -39204167543), (-7038058860, -2816441115), (34264963023, 36242226405)]
    [ ⟨100000, [0, 1, 0],
      [[44108, 232, 0, -4], [-3537, 486, -6, -1], [-7029, -32, -9, -1]], 204⟩,
      ⟨100000, [0, -1, 0],
      [[-43767, -215, -12, 0], [3569, -479, 0, -1], [7036, 33, 8, 0]], -202⟩,
      ⟨100000, [1, 0, 0],
      [[23457, -264, -11, 0], [-11344, -212, -8, 0], [3741, 116, 5, 0]], 106⟩,
      ⟨100000, [-1, 0, 0],
      [[-23068, 268, 6, 0], [11354, 214, 6, 0], [-3738, -116, -5, 0]], -103⟩,
      ⟨100000, [0, 0, 1],
      [[33050, 52, 5, 0], [14903, -268, 5, 0], [3299, -82, 4, 0]], 147⟩,
      ⟨100000, [0, 0, -1],
      [[-32787, -47, 0, -1], [-14909, 267, -9, 0], [-3295, 83, -3, 0]], -145⟩,
      ⟨1000000, [-3, -1, 0],
      [[-1137830, 5816, 226, 0], [375990, 1588, 226, 0], [-41834, -3145, -64, -6]], -515⟩ ]
    (by decide +kernel)

theorem upper_8 : DegreeDiameter.UpperBound 8 3 453 := by
  have hsum : 4 ≤ ∑ j ∈ range 3, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 3 4 453 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_8_0 (h.toDefE (by omega))
  · exact missing_8_1 (h.toDefE (by omega))
  · exact missing_8_2 (h.toDefE (by omega))
  · exact missing_8_3 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
