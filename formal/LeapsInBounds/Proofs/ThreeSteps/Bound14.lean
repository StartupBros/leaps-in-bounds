import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 14 excludes defects below 5. -/

theorem missing_14_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 14 3 0 :=
  no_defE_of_cert 10000000000
    [(-53820662423, -53820662418), (-4952385232, -4952385227), (48773047648, 48773047653)]
    ⟨100000, [0, 1, 0],
      [[46674, 0, 0, 0], [-1923, 0, 0, 0], [-3809, 0, 0, 0]], 1203⟩
    ⟨100000, [0, -1, 0],
      [[-46636, 0, 0, 0], [1923, 0, 0, 0], [3809, 0, 0, 0]], -1202⟩
    (by decide +kernel)

theorem missing_14_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 14 3 1 :=
  no_defE_of_cert 10000000000
    [(-54018931635, -53619989109), (-5333559401, -4571747981), (48590679614, 48953548513)]
    ⟨100000, [0, 1, 0],
      [[46693, 67, -7, 0], [-1923, 142, 0, 0], [-3809, -5, 0, 0]], 1203⟩
    ⟨1000000, [0, -1, 0],
      [[-466540, -672, -112, 0], [19226, -1424, 0, 0], [38095, 54, 0, 0]], -1202⟩
    (by decide +kernel)

theorem missing_14_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 14 3 2 :=
  no_defE_of_cert 10000000000
    [(-54214872187, -53416832170), (-5715400050, -4191519900), (48406392085, 49132232223)]
    ⟨1000000, [0, 1, 0],
      [[466724, 684, 0, -12], [-19210, 1429, -8, -4], [-38099, -53, -8, -1]], 1202⟩
    ⟨100000, [0, -1, 0],
      [[-46644, -67, -2, 0], [1923, -142, 0, 0], [3810, 5, 1, 0]], -1201⟩
    (by decide +kernel)

theorem missing_14_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 14 3 3 :=
  no_defE_of_cert 10000000000
    [(-54408555706, -53211107653), (-6098038990, -3811574587), (48220130290, 49309146645)]
    ⟨1000000, [0, 1, 0],
      [[466909, 673, 0, 0], [-19182, 1426, -8, 0], [-38099, -54, -8, 0]], 1202⟩
    ⟨1000000000, [0, -1, 0],
      [[-466652629, -672389, -23514, -202], [19226071, -1425196, 169, -316], [38107737, 53825, 6439, 29]], -1201⟩
    (by decide +kernel)

theorem missing_14_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 14 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-54600050274, -53002726847), (-6481610761, -3431786576), (48031836848, 49484337610)]
    ⟨1000000000, [0, 1, 0],
      [[466678068, 672839, 23667, 233, 70, 7530], [-19226336, 1425828, -175, 303], [-38114213, -53886, -6453, -29]], 1201⟩
    ⟨1000000, [0, -1, 0],
      [[-466384, -675, -14, -5, 5, 0], [19222, -1425, -1, 0], [38115, 54, 6, 0]], -1200⟩
    (by decide +kernel)

theorem upper_14 : DegreeDiameter.UpperBound 14 3 2558 := by
  have hsum : 5 ≤ ∑ j ∈ range 3, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 3 5 2558 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_14_0 (h.toDefE (by omega))
  · exact missing_14_1 (h.toDefE (by omega))
  · exact missing_14_2 (h.toDefE (by omega))
  · exact missing_14_3 (h.toDefE (by omega))
  · exact missing_14_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
