import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 19 excludes defects below 6. -/

theorem missing_19_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 19 3 0 :=
  no_defE_of_cert 10000000000
    [(-62777802390, -62777802385), (-4965518872, -4965518867), (57743321255, 57743321260)]
    ⟨1000000, [0, 1, 0],
      [[475878, 0, 0, 0], [-13887, 0, 0, 0], [-27584, 0, 0, 0]], 3111⟩
    ⟨1000000, [0, -1, 0],
      [[-475726, 0, 0, 0], [13887, 0, 0, 0], [27584, 0, 0, 0]], -3110⟩
    (by decide +kernel)

theorem missing_19_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 19 3 2 :=
  no_defE_of_cert 10000000000
    [(-63062763537, -62488622676), (-5517649248, -4414210958), (57476974492, 58006271926)]
    ⟨10000000, [0, 1, 0],
      [[4758734, 3648, 0, -48], [-138813, 7522, -29, -14], [-275863, -203, -22, -2]], 3110⟩
    ⟨1000000, [0, -1, 0],
      [[-475762, -360, -9, 0], [13887, -751, 0, 0], [27587, 21, 2, 0]], -3109⟩
    (by decide +kernel)

theorem missing_19_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 19 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-63343666571, -62195053273), (-6070886092, -3863445688), (57207112257, 58265939368)]
    ⟨10000000, [0, 0, 1],
      [[2926505, 3195, -24, -2, 2, 0], [896472, -4002, 32, 0], [132342, -849, 7, 0]], 1900⟩
    ⟨100000000, [0, 0, -1],
      [[-29256635, -32020, 1305, -507, 507, 266], [-8964698, 40186, -372, 0], [-1323115, 8486, -17, -26]], -1899⟩
    (by decide +kernel)

theorem upper_19 : DegreeDiameter.UpperBound 19 3 6512 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 3 6 6512 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_19_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_19_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_19_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
