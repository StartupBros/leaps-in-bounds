module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(10, 3) ≤ M(10, 3) - 3 = 908`

Every order from `M(10, 3)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_10_3_0 : ¬ DefE G 10 3 0 :=
  no_defE_of_cert 1000000000
    [(-4532930638, -4532930633), (-493151955, -493151950), (4026082585, 4026082590)]
    ⟨1000000, [0, 1, 0],
      [[452044, 1341, 0], [-27762, 2920, 0], [-54774, -158, 0]], 417⟩
    ⟨1000000, [0, -1, 0],
      [[-451770, -1341, 0], [27762, -2920, 0], [54774, 158, 0]], -416⟩
    (by decide +kernel)

theorem no_defE_10_3_1 : ¬ DefE G 10 3 1 :=
  no_defE_of_cert 100000000
    [(-456155282, -450369863), (-54801444, -43844718), (399999999, 405171307)]
    ⟨1000000, [1, 0, 0],
      [[231749, -1863, -57], [-102211, -1318, -34], [28939, 610, 17]], 210⟩
    ⟨1000000, [-1, 0, 0],
      [[-231730, 1863, 46], [102211, 1318, 35], [-28939, -610, -17]], -209⟩
    (by decide +kernel)

theorem no_defE_10_3_2 : ¬ DefE G 10 3 2 :=
  no_defE_of_cert 1000000
    [(-4589600, -4473819), (-603092, -383844), (3973442, 4076913)]
    ⟨100000, [0, 1, 0],
      [[45235, 133, 4], [-2779, 293, 2], [-5481, -16, -3]], 416⟩
    ⟨100000, [0, -1, 0],
      [[-45176, -133, -4], [2776, -293, 0], [5484, 16, 3]], -415⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 3) ≤ M(10, 3) - 3 = 908`. -/
theorem upper_10_3 : DegreeDiameter.UpperBound 10 3 908 := by
  have ht : 3 ≤ ∑ j ∈ Finset.range 3, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 3 3 908 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_3_0 (h.toDefE (by omega))
  · exact no_defE_10_3_1 (h.toDefE (by omega))
  · exact no_defE_10_3_2 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
