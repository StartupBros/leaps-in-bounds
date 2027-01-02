import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case15_5_24
import LeapsInBounds.Proofs.CageLifts.Case15_5_26
import LeapsInBounds.Proofs.CageThree_15_11

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_15_11 : Cage.LowerBound 15 11 620594 := by
  refine lower_of_prior_odd 15 5 24 28 620590 620594 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageThree.lower_15_11
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_15_5_24 h
  · exact absurd even (by decide)
  · exact exclude_15_5_26 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
