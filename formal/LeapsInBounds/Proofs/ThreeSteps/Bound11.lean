import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 11 excludes defects below 6. -/

theorem missing_11_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 11 3 0 :=
  no_defE_of_cert 10000000000
    [(-47601930552, -47601930547), (-4938280897, -4938280892), (42540211442, 42540211447)]
    ⟨100000, [0, 1, 0],
      [[45724, 0, 0, 0], [-2499, 0, 0, 0], [-4937, 0, 0, 0]], 564⟩
    ⟨100000, [0, -1, 0],
      [[-45643, 0, 0, 0], [2499, 0, 0, 0], [4937, 0, 0, 0]], -563⟩
    (by decide +kernel)

theorem missing_11_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 11 3 2 :=
  no_defE_of_cert 10000000000
    [(-48112927560, -47072231121), (-5928449600, -3952758048), (42065685605, 43000680723)]
    ⟨100000, [0, 1, 0],
      [[45719, 113, 0, -2], [-2495, 239, -2, -1], [-4940, -11, -2, 0]], 563⟩
    ⟨100000, [0, -1, 0],
      [[-45662, -110, -5, 0], [2499, -238, 0, 0], [4940, 12, 2, 0]], -562⟩
    (by decide +kernel)

theorem missing_11_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 11 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-48606888282, -46521877556), (-6926271650, -2969010824), (41575899104, 43448149209)]
    ⟨1000000, [0, 1, 0],
      [[457125, 1109, 54, 0, 0, 18], [-24988, 2387, 0, 0], [-49438, -117, -18, 0]], 562⟩
    ⟨1000000, [0, -1, 0],
      [[-456520, -1110, -22, -14, 14, 0], [24978, -2384, -3, 0], [49443, 118, 18, 0]], -561⟩
    (by decide +kernel)

theorem upper_11 : DegreeDiameter.UpperBound 11 3 1216 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 3 6 1216 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_11_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_11_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_11_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
