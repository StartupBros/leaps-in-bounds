import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case15_4_14
import LeapsInBounds.Proofs.CageRange_15_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_15_9 : Cage.LowerBound 15 9 44342 := by
  refine lower_of_prior_odd 15 4 14 16 44340 44342 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_15_9
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_15_4_14 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
