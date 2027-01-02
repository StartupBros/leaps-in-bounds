import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 17 excludes defects below 6. -/

theorem missing_17_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 17 3 0 :=
  no_defE_of_cert 10000000000
    [(-59364306055, -59364306050), (-4961242623, -4961242618), (54325548670, 54325548675)]
    ⟨100000, [0, 1, 0],
      [[47302, 0, 0, 0], [-1562, 0, 0, 0], [-3100, 0, 0, 0]], 2204⟩
    ⟨1000000, [0, -1, 0],
      [[-472808, 0, 0, 0], [15622, 0, 0, 0], [31004, 0, 0, 0]], -2203⟩
    (by decide +kernel)

theorem missing_17_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 17 3 2 :=
  no_defE_of_cert 10000000000
    [(-59684867002, -59038060039), (-5581981594, -4341668735), (54026535735, 54620041636)]
    ⟨1000000, [-1, -3, 0],
      [[-1649734, -545, -30, 0], [126689, -2401, 5, 0], [76858, -55, 7, 0]], -7676⟩
    ⟨1000000, [1, 3, 0],
      [[1649835, 545, 30, 0], [-126689, 2401, -5, 0], [-76858, 55, -7, 0]], 7677⟩
    (by decide +kernel)

theorem missing_17_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 17 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-60000000002, -58705851231), (-6204340779, -3722813230), (53722813230, 54910192012)]
    ⟨1000000, [0, 1, 0],
      [[472992, 452, 13, 0, 0, 4], [-15622, 947, 0, 0], [-31015, -29, -3, 0]], 2202⟩
    ⟨10000000, [0, -1, 0],
      [[-4728241, -4521, -92, -20, 20, 0], [156211, -9474, -2, 0], [310154, 293, 28, 0]], -2201⟩
    (by decide +kernel)

theorem upper_17 : DegreeDiameter.UpperBound 17 3 4636 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 3 6 4636 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_17_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_17_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_17_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
