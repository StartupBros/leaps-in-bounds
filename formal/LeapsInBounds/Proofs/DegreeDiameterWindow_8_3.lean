module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(8, 3) ≤ M(8, 3) - 3 = 454`

Every order from `M(8, 3)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_8_3_0 : ¬ DefE G 8 3 0 :=
  no_defE_of_cert 1000000000
    [(-4037853242, -4037853237), (-491230724, -491230719), (3529083958, 3529083963)]
    ⟨1000000, [0, 0, 1],
      [[328384, 489, 0], [148878, -2648, 0], [32872, -823, 0]], 147⟩
    ⟨1000000, [0, 0, -1],
      [[-327837, -489, 0], [-148878, 2648, 0], [-32872, 823, 0]], -146⟩
    (by decide +kernel)

theorem no_defE_8_3_1 : ¬ DefE G 8 3 1 :=
  no_defE_of_cert 100000000
    [(-407455546, -399999999), (-56155282, -42123601), (349579147, 356155282)]
    ⟨1000000, [0, 1, 0],
      [[438474, 2133, 105], [-35685, 4759, -3], [-70208, -328, -76]], 204⟩
    ⟨1000000, [0, -1, 0],
      [[-438430, -2133, -143], [35685, -4759, 4], [70208, 328, 74]], -203⟩
    (by decide +kernel)

theorem no_defE_8_3_2 : ¬ DefE G 8 3 2 :=
  no_defE_of_cert 1000000
    [(-4110197, -3960892), (-632358, -351420), (3461616, 3593252)]
    ⟨100000, [1, 2, 0],
      [[111083, 169, 9], [-18472, 744, -9], [-10320, 50, -11]], 512⟩
    ⟨1000000, [-1, -2, 0],
      [[-1110218, -1653, -149], [184737, -7431, 88], [103215, -496, 102]], -511⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 3) ≤ M(8, 3) - 3 = 454`. -/
theorem upper_8_3 : DegreeDiameter.UpperBound 8 3 454 := by
  have ht : 3 ≤ ∑ j ∈ Finset.range 3, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 3 3 454 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_3_0 (h.toDefE (by omega))
  · exact no_defE_8_3_1 (h.toDefE (by omega))
  · exact no_defE_8_3_2 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
