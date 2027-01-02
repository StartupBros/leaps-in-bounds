import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 18 excludes defects below 5. -/

theorem missing_18_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 3 0 :=
  no_defE_of_cert 10000000000
    [(-61095890023, -61095890018), (-4963505582, -4963505577), (56059395597, 56059395602)]
    ⟨1000000, [0, 1, 0],
      [[474448, 0, 0, 0], [-14704, 0, 0, 0], [-29194, 0, 0, 0]], 2631⟩
    ⟨100000, [0, -1, 0],
      [[-47427, 0, 0, 0], [1470, 0, 0, 0], [2919, 0, 0, 0]], -2630⟩
    (by decide +kernel)

theorem missing_18_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 3 1 :=
  no_defE_of_cert 10000000000
    [(-61247348392, -60943212942), (-5255574684, -4671679875), (55919028265, 56198787629)]
    ⟨1000000, [0, 1, 0],
      [[474535, 402, -32, 0], [-14704, 840, 0, 0], [-29196, -24, 0, 0]], 2631⟩
    ⟨1000000, [0, -1, 0],
      [[-474355, -402, -50, 0], [14704, -840, 0, 0], [29196, 24, 0, 0]], -2630⟩
    (by decide +kernel)

theorem missing_18_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 3 2 :=
  no_defE_of_cert 10000000000
    [(-61397613699, -60789290602), (-5547931579, -4380053545), (55777667242, 56337222183)]
    ⟨10000000, [1, 4, 0],
      [[21291511, 8685, 132, -9], [-1365059, 29698, -113, 0], [-1015826, 245, -86, 0]], 11795⟩
    ⟨1000000, [-1, -4, 0],
      [[-2129013, -867, -36, 0], [136520, -2970, 4, 0], [101585, -24, 8, 0]], -11794⟩
    (by decide +kernel)

theorem missing_18_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 3 3 :=
  no_defE_of_cert 10000000000
    [(-61546710712, -60634095472), (-5840621094, -4088582861), (55635293571, 56474716569)]
    ⟨10000000, [0, 1, 0],
      [[4745283, 4033, 0, -3], [-146829, 8408, -35, 0], [-291975, -243, -27, 0]], 2630⟩
    ⟨10000000, [0, -1, 0],
      [[-4744050, -4020, -110, -1], [147037, -8404, 0, -1], [292006, 244, 22, 0]], -2629⟩
    (by decide +kernel)

theorem missing_18_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 18 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-61694663367, -60477599017), (-6133688564, -3797224327), (55491887691, 56611287583)]
    ⟨10000000, [1, 3, 0],
      [[16547705, 4753, 280, -30, 30, 83], [-1218219, 21310, -40, 0], [-723970, 489, -54, 0]], 9162⟩
    ⟨10000000, [-1, -3, 0],
      [[-16546904, -4659, -252, -1, 1, 0], [1218249, -21301, 40, -2], [723970, -488, 53, 0]], -9161⟩
    (by decide +kernel)

theorem upper_18 : DegreeDiameter.UpperBound 18 3 5522 := by
  have hsum : 5 ≤ ∑ j ∈ range 3, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 3 5 5522 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_18_0 (h.toDefE (by omega))
  · exact missing_18_1 (h.toDefE (by omega))
  · exact missing_18_2 (h.toDefE (by omega))
  · exact missing_18_3 (h.toDefE (by omega))
  · exact missing_18_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
