import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 20 excludes defects below 5. -/

theorem missing_20_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 3 0 :=
  no_defE_of_cert 10000000000
    [(-64414084654, -64414084649), (-4967321651, -4967321646), (59381406297, 59381406302)]
    ⟨100000, [0, 1, 0],
      [[47713, 0, 0, 0], [-1316, 0, 0, 0], [-2614, 0, 0, 0]], 3646⟩
    ⟨100000, [0, -1, 0],
      [[-47701, 0, 0, 0], [1316, 0, 0, 0], [2614, 0, 0, 0]], -3645⟩
    (by decide +kernel)

theorem missing_20_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 3 1 :=
  no_defE_of_cert 10000000000
    [(-64549511223, -64277738529), (-5228829753, -4705988703), (59255499924, 59506568285)]
    ⟨100000, [0, 1, 0],
      [[47720, 32, -2, 0], [-1316, 67, 0, 0], [-2614, -2, 0, 0]], 3646⟩
    ⟨1000000, [0, -1, 0],
      [[-477072, -324, -36, 0], [13156, -675, 0, 0], [26143, 18, 0, 0]], -3645⟩
    (by decide +kernel)

theorem missing_20_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 3 2 :=
  no_defE_of_cert 10000000000
    [(-64684034621, -64140455984), (-5490541491, -4444802634), (59128837252, 59630997478)]
    ⟨10000000, [0, 1, 0],
      [[4771351, 3284, 0, -41], [-131515, 6759, -24, -12], [-261437, -173, -18, -2]], 3645⟩
    ⟨1000000, [0, -1, 0],
      [[-477040, -324, -8, 0], [13156, -675, 0, 0], [26144, 18, 1, 0]], -3644⟩
    (by decide +kernel)

theorem missing_20_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 3 3 :=
  exclude 10000000000
    [(-64817670752, -64002219629), (-5752485560, -4183735311), (59001406060, 59754705191)]
    [ ⟨10000000, [0, 1, 0],
      [[4771983, 3251, 0, -2], [-131419, 6750, -24, 0], [-261438, -175, -18, 0]], 3645⟩,
      ⟨1000000, [0, -1, 0],
      [[-476976, -324, -8, 0], [13156, -675, 0, 0], [26146, 18, 1, 0]], -3643⟩,
      ⟨1000000, [1, 0, 0],
      [[231769, -627, -6, 0], [-73948, -316, -3, 0], [13591, 92, 1, 0]], 1763⟩,
      ⟨1000000, [-1, 0, 0],
      [[-231564, 627, 1, 0], [73955, 316, 1, 0], [-13590, -92, -1, 0]], -1760⟩,
      ⟨10000000, [0, 0, 1],
      [[2912282, 3023, -24, 0], [871040, -3590, 27, 0], [125550, -745, 6, 0]], 2212⟩,
      ⟨1000000, [0, 0, -1],
      [[-291133, -302, 2, 0], [-87104, 359, -3, 0], [-12555, 74, -1, 0]], -2210⟩,
      ⟨10000000, [-1, -7, 0],
      [[-35713926, -16433, -506, -2], [1660418, -44078, 28, -3], [1694300, 307, 91, 0]], -27270⟩ ]
    (by decide +kernel)

theorem missing_20_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 20 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-64950435070, -63863011539), (-6014690907, -3922758732), (58873193800, 59877702449)]
    ⟨1000000000, [0, 1, 0],
      [[477117071, 324330, 8043, 36, 12, 2366], [-13156329, 674905, -26, 47], [-26147259, -17536, -1421, -3]], 3644⟩
    ⟨1000000, [0, -1, 0],
      [[-477016, -324, -6, -1, 1, 0], [13156, -675, 0, 0], [26147, 18, 1, 0]], -3643⟩
    (by decide +kernel)

theorem upper_20 : DegreeDiameter.UpperBound 20 3 7616 := by
  have hsum : 5 ≤ ∑ j ∈ range 3, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 3 5 7616 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_20_0 (h.toDefE (by omega))
  · exact missing_20_1 (h.toDefE (by omega))
  · exact missing_20_2 (h.toDefE (by omega))
  · exact missing_20_3 (h.toDefE (by omega))
  · exact missing_20_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
