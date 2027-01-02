import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 15 excludes defects below 6. -/

theorem missing_15_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 15 3 0 :=
  no_defE_of_cert 10000000000
    [(-55732639398, -55732639393), (-4955755649, -4955755644), (50688395040, 50688395045)]
    ⟨1000000, [0, 1, 0],
      [[468973, 0, 0, 0], [-17853, 0, 0, 0], [-35393, 0, 0, 0]], 1492⟩
    ⟨100000, [0, -1, 0],
      [[-46866, 0, 0, 0], [1785, 0, 0, 0], [3539, 0, 0, 0]], -1491⟩
    (by decide +kernel)

theorem missing_15_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 15 3 2 :=
  no_defE_of_cert 10000000000
    [(-56098843908, -55358461310), (-5664602493, -4248636654), (50347480560, 51023063805)]
    ⟨10000000, [1, 3, 0],
      [[16380767, 7629, 434, 2], [-1382065, 31255, -80, 5], [-876955, 697, -115, 0]], 5202⟩
    ⟨100000, [-1, -3, 0],
      [[-163791, -76, -4, 0], [13821, -313, 1, 0], [8770, -7, 1, 0]], -5201⟩
    (by decide +kernel)

theorem missing_15_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 15 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-56457513113, -54975827910), (-6375954438, -3542486887), (49999999998, 51351782351)]
    ⟨100000000, [-1, -4, 0],
      [[-210714067, -134757, -6238, -34, 37, 0], [15607575, -436006, 806, -75], [12313053, -2640, 1632, 3]], -6688⟩
    ⟨10000000, [1, 4, 0],
      [[21072096, 13546, 633, -12, 14, 199], [-1560682, 43622, -79, 2], [-1231293, 267, -163, -1]], 6689⟩
    (by decide +kernel)

theorem upper_15 : DegreeDiameter.UpperBound 15 3 3160 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 3 6 3160 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_15_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_15_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_15_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
