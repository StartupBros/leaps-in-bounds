module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
import Mathlib.Tactic

/-!
# `N(18, 3) ≤ M(18, 3) - 3 = 5524`

Every order from `M(18, 3)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowSmall`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_18_3_0 : ¬ DefE G 18 3 0 :=
  no_defE_of_cert 1000000000
    [(-6109589005, -6109589000), (-496350560, -496350555), (5605939557, 5605939562)]
    ⟨1000000, [1, 0, 0],
      [[231426, -740, 0], [-77698, -391, 0], [15206, 122, 0]], 1276⟩
    ⟨1000000, [-1, 0, 0],
      [[-231381, 740, 0], [77698, 391, 0], [-15206, -122, 0]], -1275⟩
    (by decide +kernel)

theorem no_defE_18_3_1 : ¬ DefE G 18 3 1 :=
  no_defE_of_cert 100000000
    [(-612473484, -609432129), (-52555747, -46716798), (559190282, 561987877)]
    ⟨10000000, [1, 0, 0],
      [[2313963, -7399, -81], [-777020, -3915, -39], [152076, 1219, 13]], 1276⟩
    ⟨10000000, [-1, 0, 0],
      [[-2313926, 7399, 75], [777020, 3915, 39], [-152076, -1219, -13]], -1275⟩
    (by decide +kernel)

theorem no_defE_18_3_2 : ¬ DefE G 18 3 2 :=
  no_defE_of_cert 1000000
    [(-6139763, -6078928), (-554795, -438004), (5577765, 5633724)]
    ⟨10000000, [1, 4, 0],
      [[21291431, 8679, 142], [-1365075, 29698, -106], [-1015826, 245, -86]], 11795⟩
    ⟨1000000, [-1, -4, 0],
      [[-2129026, -859, -28], [136520, -2970, 4], [101586, -24, 8]], -11794⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWindow

open LeapsInBounds.Proofs.RegularWindow

/-- `N(18, 3) ≤ M(18, 3) - 3 = 5524`. -/
theorem upper_18_3 : DegreeDiameter.UpperBound 18 3 5524 := by
  have ht : 3 ≤ ∑ j ∈ Finset.range 3, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 3 3 5524 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_3_0 (h.toDefE (by omega))
  · exact no_defE_18_3_1 (h.toDefE (by omega))
  · exact no_defE_18_3_2 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWindow
