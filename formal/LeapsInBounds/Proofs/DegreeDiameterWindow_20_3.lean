module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(20, 3) ≤ M(20, 3) - 3 = 7618`

Every order from `M(20, 3)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_20_3_0 : ¬ DefE G 20 3 0 :=
  no_defE_of_cert 1000000000
    [(-6441408468, -6441408463), (-496732167, -496732162), (5938140627, 5938140632)]
    ⟨1000000, [0, 1, 0],
      [[477098, 324, 0], [-13156, 675, 0], [-26142, -18, 0]], 3646⟩
    ⟨1000000, [0, -1, 0],
      [[-477065, -324, 0], [13156, -675, 0], [26142, 18, 0]], -3645⟩
    (by decide +kernel)

theorem no_defE_20_3_1 : ¬ DefE G 20 3 1 :=
  no_defE_of_cert 100000000
    [(-645495113, -642777385), (-52288298, -47059887), (592554999, 595065683)]
    ⟨100000000, [0, 1, 0],
      [[47709227, 32414, 784], [-1315624, 67462, -2], [-2614300, -1752, -143]], 3646⟩
    ⟨10000000, [0, -1, 0],
      [[-4770909, -3241, -82], [131562, -6746, 0], [261430, 175, 14]], -3645⟩
    (by decide +kernel)

theorem no_defE_20_3_2 : ¬ DefE G 20 3 2 :=
  no_defE_of_cert 1000000
    [(-6468405, -6414044), (-549056, -444479), (5912882, 5963101)]
    ⟨10000000, [0, 1, 0],
      [[4771157, 3248, 83], [-131562, 6748, 0], [-261443, -175, -14]], 3645⟩
    ⟨10000000, [0, -1, 0],
      [[-4770595, -3246, -83], [131562, -6747, 0], [261444, 175, 14]], -3644⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(20, 3) ≤ M(20, 3) - 3 = 7618`. -/
theorem upper_20_3 : DegreeDiameter.UpperBound 20 3 7618 := by
  have ht : 3 ≤ ∑ j ∈ Finset.range 3, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 3 3 7618 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_20_3_0 (h.toDefE (by omega))
  · exact no_defE_20_3_1 (h.toDefE (by omega))
  · exact no_defE_20_3_2 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
