module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(6, 3) ≤ M(6, 3) - 3 = 184`

Every order from `M(6, 3)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_6_3_0 : ¬ DefE G 6 3 0 :=
  no_defE_of_cert 1000000000
    [(-3467859213, -3467859208), (-487811950, -487811945), (2955671156, 2955671161)]
    ⟨1000000, [1, 0, 0],
      [[238793, -3977, 0], [-128921, -3888, 0], [52240, 2681, 0]], 44⟩
    ⟨1000000, [-1, 0, 0],
      [[-237456, 3977, 0], [128921, 3888, 0], [-52240, -2681, 0]], -43⟩
    (by decide +kernel)

theorem no_defE_6_3_1 : ¬ DefE G 6 3 1 :=
  no_defE_of_cert 100000000
    [(-351881670, -341421356), (-58578644, -39069927), (290951596, 300000001)]
    ⟨100000, [1, 0, 0],
      [[23791, -400, -35], [-12917, -391, -23], [5243, 270, 19]], 44⟩
    ⟨1000000, [-1, 0, 0],
      [[-237799, 3997, 188], [129166, 3906, 261], [-52425, -2695, -185]], -43⟩
    (by decide +kernel)

theorem no_defE_6_3_2 : ¬ DefE G 6 3 2 :=
  no_defE_of_cert 1000000
    [(-3567420, -3357461), (-685222, -293899), (2861318, 3042684)]
    ⟨10000, [0, 1, 0],
      [[4170, 39, 1], [-500, 92, 0], [-979, -9, -3]], 80⟩
    ⟨100000, [0, -1, 0],
      [[-41437, -388, -26], [4993, -917, 1], [9804, 88, 28]], -79⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(6, 3) ≤ M(6, 3) - 3 = 184`. -/
theorem upper_6_3 : DegreeDiameter.UpperBound 6 3 184 := by
  have ht : 3 ≤ ∑ j ∈ Finset.range 3, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 3 3 184 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_6_3_0 (h.toDefE (by omega))
  · exact no_defE_6_3_1 (h.toDefE (by omega))
  · exact no_defE_6_3_2 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
